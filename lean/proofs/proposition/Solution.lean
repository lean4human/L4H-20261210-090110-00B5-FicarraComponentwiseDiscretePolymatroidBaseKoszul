import Target

universe u

private def cdpVec (x y : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then x else y

private def cdpFacetsList : List (Fin 2 → ℕ) :=
  [cdpVec 0 5, cdpVec 1 3, cdpVec 3 2, cdpVec 4 1, cdpVec 5 0]

private def cdpP : Set (Fin 2 → ℕ) :=
  {a | ∃ f ∈ cdpFacetsList, a ≤ f}

private lemma cdpVec_apply_zero (x y : ℕ) : cdpVec x y 0 = x := rfl
private lemma cdpVec_apply_one (x y : ℕ) : cdpVec x y 1 = y := rfl

private lemma cdp_le_iff (a b : Fin 2 → ℕ) : a ≤ b ↔ a 0 ≤ b 0 ∧ a 1 ≤ b 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

private lemma cdp_eq_iff (a b : Fin 2 → ℕ) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1

private lemma cdpP_mem_iff (a : Fin 2 → ℕ) :
    a ∈ cdpP ↔
      (a 0 = 0 ∧ a 1 ≤ 5) ∨
      (a 0 ≤ 1 ∧ a 1 ≤ 3) ∨
      (a 0 ≤ 3 ∧ a 1 ≤ 2) ∨
      (a 0 ≤ 4 ∧ a 1 ≤ 1) ∨
      (a 0 ≤ 5 ∧ a 1 = 0) := by
  simp only [cdpP, Set.mem_ofPred_eq, cdpFacetsList, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, cdp_le_iff, cdpVec_apply_zero, cdpVec_apply_one]
  omega

private lemma cdpFacets_eq :
    ficarraFacets cdpP =
      {cdpVec 0 5, cdpVec 1 3, cdpVec 3 2, cdpVec 4 1, cdpVec 5 0} := by
  ext a
  simp only [ficarraFacets, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    cdpP_mem_iff, cdp_le_iff, cdp_eq_iff, cdpVec_apply_zero, cdpVec_apply_one]
  constructor
  · rintro ⟨ha, hmax⟩
    have h0 := hmax (cdpVec 0 5) (by simp [cdpVec])
    have h1 := hmax (cdpVec 1 3) (by simp [cdpVec])
    have h2 := hmax (cdpVec 3 2) (by simp [cdpVec])
    have h3 := hmax (cdpVec 4 1) (by simp [cdpVec])
    have h4 := hmax (cdpVec 5 0) (by simp [cdpVec])
    simp only [cdpVec_apply_zero, cdpVec_apply_one] at h0 h1 h2 h3 h4
    omega
  · intro ha
    refine ⟨by omega, fun b hb hle => by omega⟩

private lemma cdpP_finite : cdpP.Finite := by
  have hsub : cdpP ⊆ Set.pi Set.univ (fun _ : Fin 2 => Set.Iic 5) := by
    intro a ha i _
    rw [cdpP_mem_iff] at ha
    fin_cases i
    · change a 0 ≤ 5; omega
    · change a 1 ≤ 5; omega
  exact (Set.Finite.pi fun _ => Set.finite_Iic 5).subset hsub

private lemma cdp_ge_five_mem_layer (c : Fin 2 → ℕ) (d : ℕ)
    (hsum : c 0 + c 1 = d) (hd5 : 5 ≤ d) :
    c ∈ ficarraFacetIdealLayer cdpP d := by
  refine ⟨by rw [Fin.sum_univ_two]; exact hsum, ?_⟩
  by_cases h0 : c 0 = 0
  · exact ⟨cdpVec 0 5, by rw [cdpFacets_eq]; simp,
      (cdp_le_iff _ _).2 ⟨by simp [cdpVec], by simp [cdpVec]; omega⟩⟩
  · by_cases h1 : c 0 ≤ 2
    · exact ⟨cdpVec 1 3, by rw [cdpFacets_eq]; simp,
        (cdp_le_iff _ _).2 ⟨by simp [cdpVec]; omega, by simp [cdpVec]; omega⟩⟩
    · by_cases h2 : c 0 = 3
      · exact ⟨cdpVec 3 2, by rw [cdpFacets_eq]; simp,
          (cdp_le_iff _ _).2 ⟨by simp [cdpVec]; omega, by simp [cdpVec]; omega⟩⟩
      · by_cases h3 : c 0 = 4
        · exact ⟨cdpVec 4 1, by rw [cdpFacets_eq]; simp,
            (cdp_le_iff _ _).2 ⟨by simp [cdpVec]; omega, by simp [cdpVec]; omega⟩⟩
        · exact ⟨cdpVec 5 0, by rw [cdpFacets_eq]; simp,
            (cdp_le_iff _ _).2 ⟨by simp [cdpVec]; omega, by simp [cdpVec]⟩⟩

private lemma cdp_isCDP : ficarraIsComponentwiseDiscretePolymatroid cdpP := by
  refine ⟨cdpP_finite, ?_, ?_, ?_⟩
  · intro a ha b hba
    rcases ha with ⟨f, hf, haf⟩
    exact ⟨f, hf, le_trans hba haf⟩
  · intro i
    rw [cdpP_mem_iff]
    fin_cases i <;> simp
  · intro d a ha b hb i hbi
    rcases ha with ⟨ha_sum, fa, hfa, hfa_le⟩
    rcases hb with ⟨hb_sum, fb, hfb, hfb_le⟩
    rw [Fin.sum_univ_two] at ha_sum hb_sum
    rw [cdpFacets_eq] at hfa hfb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfa hfb
    have hfa_ge : 4 ≤ fa 0 + fa 1 := by
      rcases hfa with rfl | rfl | rfl | rfl | rfl <;> simp [cdpVec]
    have hd_ge : 4 ≤ d := by
      have h0 : fa 0 ≤ a 0 := hfa_le 0
      have h1 : fa 1 ≤ a 1 := hfa_le 1
      linarith
    have hlt5 : d ≠ 4 := by
      intro hd4
      have ha_eq : a 0 = 1 ∧ a 1 = 3 := by
        have h0 := hfa_le 0; have h1 := hfa_le 1
        rcases hfa with rfl | rfl | rfl | rfl | rfl <;> simp [cdpVec] at h0 h1 <;> omega
      have hb_eq : b 0 = 1 ∧ b 1 = 3 := by
        have h0 := hfb_le 0; have h1 := hfb_le 1
        rcases hfb with rfl | rfl | rfl | rfl | rfl <;> simp [cdpVec] at h0 h1 <;> omega
      fin_cases i
      · change b 0 < a 0 at hbi; omega
      · change b 1 < a 1 at hbi; omega
    have hd5 : 5 ≤ d := by omega
    fin_cases i
    · change b 0 < a 0 at hbi
      refine ⟨1, by omega, ?_⟩
      apply cdp_ge_five_mem_layer _ d _ hd5
      simp
      omega
    · change b 1 < a 1 at hbi
      refine ⟨0, by omega, ?_⟩
      apply cdp_ge_five_mem_layer _ d _ hd5
      simp
      omega

private lemma cdp_deg0_eq_zero (z : ℕ × (Fin 2 → ℕ))
    (hz : z ∈ ficarraBaseMonoid cdpP) : z.1 = 0 → z.2 = 0 := by
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hz
  · rintro _ ⟨_, _, rfl⟩ h
    simp at h
  · intro _
    rfl
  · intro p q _ _ ihp ihq hpq
    have hp0 : p.1 = 0 := by simp at hpq; omega
    have hq0 : q.1 = 0 := by simp at hpq; omega
    simp [ihp hp0, ihq hq0]

private lemma cdp_deg1_mem_facets (x : ℕ × (Fin 2 → ℕ))
    (hx : x ∈ ficarraBaseMonoid cdpP) (hx1 : x.1 = 1) :
    x.2 ∈ ficarraFacets cdpP := by
  have hgen : ∀ y ∈ ficarraBaseMonoid cdpP, y.1 = 1 → y.2 ∈ ficarraFacets cdpP := by
    intro y hy
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, rfl⟩ _
      exact ha
    · intro h0
      simp at h0
    · intro u v hu hv ihu ihv huv
      simp at huv
      by_cases hu1 : u.1 = 1
      · have hvz : v.1 = 0 := by omega
        simp [cdp_deg0_eq_zero v hv hvz]
        exact ihu hu1
      · have huz : u.1 = 0 := by omega
        have hv1 : v.1 = 1 := by omega
        simp [cdp_deg0_eq_zero u hu huz]
        exact ihv hv1
  exact hgen x hx hx1

private def cdpE : ℕ × (Fin 2 → ℕ) := (1, cdpVec 3 2)
private def cdpA : ℕ × (Fin 2 → ℕ) := (1, cdpVec 0 5)
private def cdpB : ℕ × (Fin 2 → ℕ) := (1, cdpVec 4 1)
private def cdpC : ℕ × (Fin 2 → ℕ) := (1, cdpVec 5 0)

private lemma cdp_pair_eq_two_e (x y : ℕ × (Fin 2 → ℕ))
    (hx : x ∈ ficarraBaseMonoid cdpP) (hy : y ∈ ficarraBaseMonoid cdpP)
    (hx1 : x.1 = 1) (hy1 : y.1 = 1) (hsum : x + y = cdpE + cdpE) :
    x = cdpE ∧ y = cdpE := by
  have hfx := cdp_deg1_mem_facets x hx hx1
  have hfy := cdp_deg1_mem_facets y hy hy1
  rw [cdpFacets_eq] at hfx hfy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfx hfy
  have h2 : x.2 + y.2 = cdpVec 3 2 + cdpVec 3 2 := congrArg Prod.snd hsum
  have h20 : x.2 0 + y.2 0 = 6 := by
    have := congrFun h2 0
    simpa [cdpVec] using this
  have h21 : x.2 1 + y.2 1 = 4 := by
    have := congrFun h2 1
    simpa [cdpVec] using this
  rcases hfx with hx2 | hx2 | hx2 | hx2 | hx2 <;>
  rcases hfy with hy2 | hy2 | hy2 | hy2 | hy2 <;>
  simp [hx2, hy2, cdpVec] at h20 h21
  exact ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩

private noncomputable def cdpPhi {K : Type u} [Field K]
    (chain : List (ℕ × (Fin 2 → ℕ)) →₀ K) : K :=
  chain [cdpE, cdpE + cdpE] + chain [cdpE + cdpE, cdpE]

private lemma cdpPhi_single {K : Type u} [Field K]
    (w : List (ℕ × (Fin 2 → ℕ))) (c : K) :
    cdpPhi (Finsupp.single w c) =
      (if w = [cdpE, cdpE + cdpE] then c else 0) +
      (if w = [cdpE + cdpE, cdpE] then c else 0) := by
  classical
  simp [cdpPhi, Finsupp.single_apply]

private lemma cdpPhi_add {K : Type u} [Field K]
    (c1 c2 : List (ℕ × (Fin 2 → ℕ)) →₀ K) :
    cdpPhi (c1 + c2) = cdpPhi c1 + cdpPhi c2 := by
  simp [cdpPhi]
  ring

private lemma cdpPhi_zero {K : Type u} [Field K] :
    cdpPhi (0 : List (ℕ × (Fin 2 → ℕ)) →₀ K) = 0 := by
  simp [cdpPhi]

private lemma cdpPhi_sum {K : Type u} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → List (ℕ × (Fin 2 → ℕ)) →₀ K) :
    cdpPhi (s.sum f) = s.sum (fun i => cdpPhi (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cdpPhi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cdpPhi_add, ih]

private lemma cdp_not_koszul (K : Type u) [Field K] :
    ¬ ficarraBaseAlgebraIsKoszul K cdpP := by
  classical
  intro hK
  have hA : cdpA ∈ ficarraBaseMonoid cdpP :=
    AddSubmonoid.subset_closure ⟨cdpVec 0 5, by rw [cdpFacets_eq]; simp, rfl⟩
  have hB : cdpB ∈ ficarraBaseMonoid cdpP :=
    AddSubmonoid.subset_closure ⟨cdpVec 4 1, by rw [cdpFacets_eq]; simp, rfl⟩
  have hC : cdpC ∈ ficarraBaseMonoid cdpP :=
    AddSubmonoid.subset_closure ⟨cdpVec 5 0, by rw [cdpFacets_eq]; simp, rfl⟩
  have hE : cdpE ∈ ficarraBaseMonoid cdpP :=
    AddSubmonoid.subset_closure ⟨cdpVec 3 2, by rw [cdpFacets_eq]; simp, rfl⟩
  have hBC : cdpB + cdpC ∈ ficarraBaseMonoid cdpP := AddSubmonoid.add_mem _ hB hC
  have hEE : cdpE + cdpE ∈ ficarraBaseMonoid cdpP := AddSubmonoid.add_mem _ hE hE
  let cyc : List (ℕ × (Fin 2 → ℕ)) →₀ K :=
    Finsupp.single [cdpA, cdpB + cdpC] (1 : K) - Finsupp.single [cdpE, cdpE + cdpE] (1 : K)
  have hcyc_deg : ficarraBarChainInDegree (ficarraBaseMonoid cdpP) 2 3 cyc := by
    intro w hw
    have hw' : w = [cdpA, cdpB + cdpC] ∨ w = [cdpE, cdpE + cdpE] := by
      by_contra h
      push Not at h
      have h0 : cyc w = 0 := by
        simp [cyc, Finsupp.sub_apply, Ne.symm h.1, Ne.symm h.2]
      exact (Finsupp.mem_support_iff.mp hw) h0
    rcases hw' with rfl | rfl
    · refine ⟨rfl, by simp [cdpA, cdpB, cdpC], ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hA, by simp [cdpA]⟩
      · exact ⟨hBC, by simp [cdpB, cdpC]⟩
    · refine ⟨rfl, by simp [cdpE], ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hE, by simp [cdpE]⟩
      · exact ⟨hEE, by simp [cdpE]⟩
  have hsum_eq : cdpA + (cdpB + cdpC) = cdpE + (cdpE + cdpE) := by
    apply Prod.ext
    · simp [cdpA, cdpB, cdpC, cdpE]
    · funext i
      fin_cases i <;> simp [cdpA, cdpB, cdpC, cdpE, cdpVec]
  have hne_w : [cdpA, cdpB + cdpC] ≠ [cdpE, cdpE + cdpE] := by
    intro h
    have h0 := congrArg (fun l => l.head!) h
    have h00 := congrFun (congrArg Prod.snd h0) 0
    simp [cdpA, cdpE, cdpVec] at h00
  have hcyc_bd : ficarraBarBoundary cyc = 0 := by
    unfold ficarraBarBoundary
    have hsupp : cyc.support = {[cdpA, cdpB + cdpC], [cdpE, cdpE + cdpE]} := by
      ext w
      simp only [cyc, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : [cdpA, cdpB + cdpC] = w
      · subst h1
        simp [hne_w.symm]
      · by_cases h2 : [cdpE, cdpE + cdpE] = w
        · subst h2
          simp [hne_w]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finsupp.sum, hsupp, Finset.sum_pair hne_w]
    have hc1 : cyc [cdpA, cdpB + cdpC] = 1 := by
      simp [cyc, hne_w.symm]
    have hc2 : cyc [cdpE, cdpE + cdpE] = -1 := by
      simp [cyc, hne_w]
    rw [hc1, hc2]
    simp [Finset.range_one, hsum_eq]
  rcases hK 2 3 (by decide) cyc hcyc_deg hcyc_bd with ⟨pre, hpre_deg, hpre_bd⟩
  have hphi_bd : cdpPhi (ficarraBarBoundary pre) = 0 := by
    unfold ficarraBarBoundary
    rw [Finsupp.sum, cdpPhi_sum]
    apply Finset.sum_eq_zero
    intro w hw
    rcases hpre_deg w hw with ⟨hlen, hsum, hmem⟩
    match w with
    | [x, y, z] =>
      have hx_mem : x ∈ ficarraBaseMonoid cdpP ∧ 0 < x.1 := hmem x (by simp)
      have hy_mem : y ∈ ficarraBaseMonoid cdpP ∧ 0 < y.1 := hmem y (by simp)
      have hz_mem : z ∈ ficarraBaseMonoid cdpP ∧ 0 < z.1 := hmem z (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      have hx1 : x.1 = 1 := by omega
      have hy1 : y.1 = 1 := by omega
      have hz1 : z.1 = 1 := by omega
      have hrange : Finset.range (([x, y, z] : List (ℕ × (Fin 2 → ℕ))).length - 1) = {0, 1} := by
        simp only [List.length_cons, List.length_nil]
        decide
      rw [hrange, Finset.sum_pair (by decide), cdpPhi_add]
      simp only [List.take, List.drop, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.nil_append, List.cons_append, cdpPhi_single]
      have h1 : ([x + y, z] = [cdpE, cdpE + cdpE]) ↔ False := by
        simp only [List.cons.injEq, and_true, iff_false, not_and]
        intro hxy
        have := congrArg Prod.fst hxy
        simp [cdpE, hx1, hy1] at this
      have h2 : ([x, y + z] = [cdpE + cdpE, cdpE]) ↔ False := by
        simp only [List.cons.injEq, and_true, iff_false, not_and]
        intro hx'
        have := congrArg Prod.fst hx'
        simp [cdpE, hx1] at this
      have h3 : ([x + y, z] = [cdpE + cdpE, cdpE]) ↔ (x = cdpE ∧ y = cdpE ∧ z = cdpE) := by
        simp only [List.cons.injEq, and_true]
        constructor
        · rintro ⟨hxy, rfl⟩
          rcases cdp_pair_eq_two_e x y hx_mem.1 hy_mem.1 hx1 hy1 hxy with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      have h4 : ([x, y + z] = [cdpE, cdpE + cdpE]) ↔ (x = cdpE ∧ y = cdpE ∧ z = cdpE) := by
        simp only [List.cons.injEq, and_true]
        constructor
        · rintro ⟨rfl, hyz⟩
          rcases cdp_pair_eq_two_e y z hy_mem.1 hz_mem.1 hy1 hz1 hyz with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      simp only [h1, h2, h3, h4]
      by_cases hall : x = cdpE ∧ y = cdpE ∧ z = cdpE <;> simp [hall]
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen
    | _ :: _ :: _ :: _ :: _ => simp at hlen
  have hphi_cyc : cdpPhi cyc = -1 := by
    have hne1 : [cdpA, cdpB + cdpC] ≠ [cdpE + cdpE, cdpE] := by
      intro h
      have h0 := congrArg (fun l => l.head!) h
      have h01 := congrArg Prod.fst h0
      simp [cdpA, cdpE] at h01
    have hne2 : [cdpE, cdpE + cdpE] ≠ [cdpE + cdpE, cdpE] := by
      intro h
      have h0 := congrArg (fun l => l.head!) h
      have h01 := congrArg Prod.fst h0
      simp [cdpE] at h01
    simp [cdpPhi, cyc, Finsupp.sub_apply, hne_w, hne1, hne2]
  rw [hpre_bd, hphi_cyc] at hphi_bd
  exact neg_ne_zero.mpr one_ne_zero hphi_bd

theorem wishpool_disproof : ¬ wishpool_target_prop.{u} := by
  intro h
  exact cdp_not_koszul (ULift.{u} ℚ) (h (ULift.{u} ℚ) 2 (by decide) cdpP cdp_isCDP)
