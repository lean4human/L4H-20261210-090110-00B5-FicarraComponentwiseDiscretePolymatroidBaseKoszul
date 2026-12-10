import Mathlib

universe u

def ficarraFacets {n : ℕ} (P : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {a | a ∈ P ∧ ∀ b ∈ P, a ≤ b → a = b}

/-- Exponents of the monomials of ordinary degree d in the facet ideal. -/
def ficarraFacetIdealLayer {n : ℕ} (P : Set (Fin n → ℕ)) (d : ℕ) :
    Set (Fin n → ℕ) :=
  {a | (Finset.univ.sum fun i : Fin n => a i) = d ∧ ∃ b ∈ ficarraFacets P, b ≤ a}

def ficarraIsComponentwiseDiscretePolymatroid {n : ℕ}
    (P : Set (Fin n → ℕ)) : Prop :=
  P.Finite ∧
    (∀ a ∈ P, ∀ b : Fin n → ℕ, b ≤ a → b ∈ P) ∧
    (∀ i : Fin n, (fun j : Fin n => if j = i then 1 else 0) ∈ P) ∧
    ∀ d : ℕ, ∀ a ∈ ficarraFacetIdealLayer P d, ∀ b ∈ ficarraFacetIdealLayer P d,
      ∀ i : Fin n, b i < a i →
        ∃ j : Fin n, a j < b j ∧
          (fun k : Fin n =>
            (a k - (if k = i then 1 else 0)) + (if k = j then 1 else 0)) ∈
              ficarraFacetIdealLayer P d

/-- The monoid indexes the monomial basis of the base algebra. The first
coordinate records the t-degree and the second records the x-exponents. -/
def ficarraBaseMonoid {n : ℕ} (P : Set (Fin n → ℕ)) :
    AddSubmonoid (ℕ × (Fin n → ℕ)) :=
  AddSubmonoid.closure ((fun a : Fin n → ℕ => ((1 : ℕ), a)) '' ficarraFacets P)

/-- Chains in the normalized bar complex of the base algebra in homological
degree i and internal t-degree d. Positive t-degree selects the augmentation ideal. -/
def ficarraBarChainInDegree {n : ℕ} {K : Type u} [Field K]
    (M : AddSubmonoid (ℕ × (Fin n → ℕ))) (i d : ℕ)
    (chain : List (ℕ × (Fin n → ℕ)) →₀ K) : Prop :=
  ∀ word ∈ chain.support,
    word.length = i ∧ (word.map fun a => a.1).sum = d ∧
      ∀ a ∈ word, a ∈ M ∧ 0 < a.1

/-- The signed sum multiplying adjacent monomials in a bar word. -/
noncomputable def ficarraBarBoundary {n : ℕ} {K : Type u} [Field K]
    (chain : List (ℕ × (Fin n → ℕ)) →₀ K) :
    List (ℕ × (Fin n → ℕ)) →₀ K := by
  classical
  exact chain.sum fun word coefficient =>
    (Finset.range (word.length - 1)).sum fun j =>
      Finsupp.single
        (word.take j ++ ((word[j]! + word[j + 1]!) :: word.drop (j + 2)))
        (((-1 : K) ^ (j + 1)) * coefficient)

/-- Vanishing of the off-diagonal graded Tor groups, expressed as exactness
of the normalized bar complex in every pair of unequal degrees. -/
def ficarraBaseAlgebraIsKoszul {n : ℕ} (K : Type u) [Field K]
    (P : Set (Fin n → ℕ)) : Prop :=
  let M := ficarraBaseMonoid P
  ∀ i d : ℕ, d ≠ i →
    ∀ cycle : List (ℕ × (Fin n → ℕ)) →₀ K,
      ficarraBarChainInDegree M i d cycle → ficarraBarBoundary cycle = 0 →
        ∃ preimage : List (ℕ × (Fin n → ℕ)) →₀ K,
          ficarraBarChainInDegree M (i + 1) d preimage ∧
            ficarraBarBoundary preimage = cycle

def wishpool_target_prop : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ), 0 < n →
    ∀ P : Set (Fin n → ℕ), ficarraIsComponentwiseDiscretePolymatroid P →
      ficarraBaseAlgebraIsKoszul K P
