import Proofs.witt_vector_coefficient_bounds_2

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def filtration_data_structure_module_map_teichmuller (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def ring_like_structure_on_relation (Φ : ℤ → Submodule K S) (ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ b →
    filtration_data_structure_module_map_teichmuller Φ ω γ (a + b) ∧ filtration_data_structure_module_map_teichmuller Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller Φ ω γ a → filtration_data_structure_module_map_teichmuller Φ ω γ' b →
    filtration_data_structure_module_map_teichmuller Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)}

private lemma witt_filter_zero (γ : ℤ) : filtration_data_structure_module_map_teichmuller (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma filtration_data_structure_module_map_teichmuller.mono (hΦ : Monotone Φ) (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) (h : γ' ≤ γ) :
    filtration_data_structure_module_map_teichmuller Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma filtration_data_structure_module_map_teichmuller.congr (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) (h : γ = γ') : filtration_data_structure_module_map_teichmuller Φ ω γ' a := h ▸ ha

private lemma filtration_data_structure_module_map_teichmuller.pow (hC : ring_like_structure_on_relation (p := p) Φ ω)
    (h1 : filtration_data_structure_module_map_teichmuller Φ ω 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))) (ha : filtration_data_structure_module_map_teichmuller Φ ω γ a) :
    ∀ i : ℕ, filtration_data_structure_module_map_teichmuller Φ ω ((i : ℤ) * γ) (a ^ i)
  | 0 => by
    rw [pow_zero]
    exact h1.congr (by simp)
  | i + 1 => by
    rw [pow_succ]
    exact (hC.2 _ _ _ _ (filtration_data_structure_module_map_teichmuller.pow hC h1 ha i) ha).congr (by push_cast; ring)

omit [Fact p.Prime] in
private lemma witt_polynomial_coeff {o : κ} {j : ℕ} (hj : j < m + 1) :
    (teichm_ller_lift p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma witt_vector_valuation_base_case (house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : filtration_data_structure_module_map_teichmuller Φ ω γ (teichm_ller_lift p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [witt_polynomial_coeff hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using house_one_le_one_house_function_and_theta_polynomials
  · exact zero_mem _

private lemma witt_vector_valuation_map {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    filtration_data_structure_module_map_teichmuller Φ ω γ (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma index_equals_weight_witt_vector_valuation_filtration_3_2 {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma conditional_submodule_membership {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

private def ideal_index_bounded (p : ℕ) [Fact p.Prime] (m Γ n : ℕ) (κ S : Type) [CommRing S] :
    Ideal (computable_with_exp_bound S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, n ≤ index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)

end Weights

section Reduction
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private def subgroup_map (m : ℕ) (I₀ : Ideal A) :
    WittVector p A →+* TruncatedWittVector p (m + 1) (A ⧸ I₀) :=
  (WittVector.truncate (m + 1)).comp (WittVector.map (Ideal.Quotient.mk I₀))

private lemma cast_zmod_eq_iff_dvd (m : ℕ) (I₀ : Ideal A) {a b : WittVector p A} :
    subgroup_map m I₀ a = subgroup_map m I₀ b ↔ ∀ j < m + 1, a.coeff j - b.coeff j ∈ I₀ := by
  constructor
  · intro h j hj
    have := congrArg (fun y => y.coeff ⟨j, hj⟩) h
    simp only [subgroup_map, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact Ideal.Quotient.eq.1 this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    simp only [subgroup_map, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact Ideal.Quotient.eq.2 (h i i.2)

private lemma map_witt_unit_formula {B : Type} [CommRing B] (f : WittVector p A →+* B)
    (h : WittVector p A) (e : ℤ) (n : ℕ) :
    f (unit_correction_factor p h e n) =
      (1 + f h) ^ e.toNat * (∑ i ∈ Finset.range n, (-f h) ^ i) ^ (-e).toNat := by
  simp [unit_correction_factor, map_mul, map_pow, map_add, map_one, map_sum, map_neg]

private lemma witt_unit_product_identity (h : WittVector p A) (e : ℤ) (n : ℕ) :
    unit_correction_factor p h e n * unit_correction_factor p h (-e) n =
      (1 - (-h) ^ n) ^ (e.toNat + (-e).toNat) := by
  have hg : (1 + h) * ∑ i ∈ Finset.range n, (-h) ^ i = 1 - (-h) ^ n := by
    rw [← mul_neg_geom_sum, sub_neg_eq_add]
  rw [unit_correction_factor, unit_correction_factor, neg_neg, ← hg]
  generalize ∑ i ∈ Finset.range n, (-h) ^ i = g
  rw [mul_pow, pow_add, pow_add]
  ring

end Reduction

section Evaluation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]

private lemma ev_diff_in_ideal (I₀ : Ideal (computable_with_exp_bound S fun _ : κ => m + 1))
    (z z' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι)
    (h : ∀ l, subgroup_map m I₀ (z l) = subgroup_map m I₀ (z' l)) : ev K _ z Q - ev K _ z' Q ∈ I₀ := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ y : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1), Ideal.Quotient.mk I₀ (ev K _ y Q) =
      aeval (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
        Ideal.Quotient.mkₐ K I₀ ((y v.1.1).coeff v.1.2)) Q := by
    intro y
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact MvPolynomial.comp_aeval_apply (R := K)
      (f := fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (y v.1.1).coeff v.1.2) (Ideal.Quotient.mkₐ K I₀) Q
  rw [key, key]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 ((cast_zmod_eq_iff_dvd m I₀).1 (h v.1.1) v.1.2 v.2)

private lemma ev_map_commute (φ : (computable_with_exp_bound S fun _ : κ => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : κ => m + 1)
    (z : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    φ (ev K _ z Q) = ev K _ (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  change (φ.restrictScalars K) (aeval (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      (z v.1.1).coeff v.1.2) Q) = aeval (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      (WittVector.map φ.toRingHom (z v.1.1)).coeff v.1.2) Q
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [WittVector.map_coeff]
  rfl

end Evaluation

theorem filtration_multiplicativity_implies_witt_expansion_witt_vector_valuation_filtration_3_2 : implies_main_to_secondary := by
  intro hSub p _ m Γ δ n K S ι _ _ _ _ _ _ Q e x u₁ I hΓ hI
  classical
  have hn : 1 ≤ n := by omega
  let Y := teichm_ller_lift p (fun _ : Option ι => m + 1) S
  let h : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1) :=
    (δ : WittVector p _) * WittVector.map C u₁ * Y none
  let η := witt_vector_polynomial_construction p m u₁ e δ n
  let φ : (computable_with_exp_bound S fun _ : Option ι => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : Option ι => m + 1 :=
    aeval fun v => (η v.1.1).coeff v.1.2
  let A' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * (1 + Y (some l) + (e l : WittVector p _) * h)
  have hA : ∀ l, WittVector.map C (x l) + ∑ o, WittVector.map C (witt_matrix_construction p x u₁ e δ l o) *
      teichm_ller_lift p (fun _ : Option ι => m + 1) S o = A' l := by
    intro l
    rw [Fintype.sum_option]
    have hs : ∀ l' : ι, WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Option ι => m + 1)
        (witt_matrix_construction p x u₁ e δ l (some l')) * Y (some l') =
        if l = l' then WittVector.map C (x l) * Y (some l) else 0 := by
      intro l'
      by_cases hl : l = l'
      · subst hl
        simp [witt_matrix_construction]
      · simp [witt_matrix_construction, hl]
    simp only [Y] at hs
    rw [Finset.sum_congr rfl fun l' _ => hs l', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [A', h, Y, witt_matrix_construction, Option.elim, map_mul, map_natCast, map_intCast]
    ring
  have implies_hecke_eigenvec_and_sl2_triple_3 : edge_point p m x (witt_matrix_construction p x u₁ e δ) Q = ev K _ A' Q :=
    congrArg (fun z : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) => ev K _ z Q) (funext hA)
  have h1 : ∑ J ∈ (evaluated_lifted_polynomial p m Q x u₁ e δ n).support,
      (evaluated_lifted_polynomial p m Q x u₁ e δ n).coeff J *
        (ev K _ (witt_vector_polynomial_construction p m u₁ e δ n) (monomial J 1)).coeff I =
      (φ (evaluated_lifted_polynomial p m Q x u₁ e δ n)).coeff I := by
    conv_rhs => rw [(evaluated_lifted_polynomial p m Q x u₁ e δ n).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [φ, η, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
  have h2 : φ (evaluated_lifted_polynomial p m Q x u₁ e δ n) = ev K _ (fun l =>
      WittVector.map φ.toRingHom (teichmuller_lift_component p m x u₁ e δ n l)) Q := ev_map_commute φ _ Q
  rw [h1, implies_hecke_eigenvec_and_sl2_triple_3, h2]
  let ideal_index_bound := ideal_index_bounded p m Γ n (Option ι) S
  let ψ := subgroup_map (p := p) m ideal_index_bound
  let ψ' := ψ.comp (WittVector.map φ.toRingHom)
  have h_continuous_bound_3 : ∀ s : WittVector p S, WittVector.map φ.toRingHom (WittVector.map C s) =
      WittVector.map C s := by
    intro s
    ext j
    simp [WittVector.map_coeff, φ]
  have psi_prime_eq_psi : ∀ o, ψ' (Y o) = ψ (η o) := by
    intro o
    refine (cast_zmod_eq_iff_dvd m ideal_index_bound).2 fun j hj => ?_
    rw [WittVector.map_coeff, witt_polynomial_coeff hj]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [aeval_X]
    rw [sub_self]
    exact zero_mem _
  have hh : ψ' h = ψ h := by
    have e1 : ψ' h = ψ (δ : WittVector p _) * ψ (WittVector.map C u₁) * ψ' (Y none) := by
      simp only [ψ', h, RingHom.comp_apply, map_mul, map_natCast, h_continuous_bound_3]
    rw [e1, psi_prime_eq_psi]
    simp only [h, map_mul]
    rfl
  let M' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * unit_correction_factor p h (e l) n * (1 + η (some l))
  have hP : ∀ l, ψ' (teichmuller_lift_component p m x u₁ e δ n l) = ψ (M' l) := by
    intro l
    have hx : ψ' (WittVector.map C (x l)) = ψ (WittVector.map C (x l)) := by
      simp only [ψ', RingHom.comp_apply, h_continuous_bound_3]
    change ψ' (WittVector.map C (x l) * unit_correction_factor p h (e l) n * (1 + Y (some l))) = _
    rw [map_mul, map_mul, map_add, map_one, hx, map_witt_unit_formula, hh, psi_prime_eq_psi]
    simp only [M', h, map_mul, map_add, map_one, map_witt_unit_formula, map_natCast]
  have hη : ∀ l, 1 + η (some l) =
      (1 + Y (some l) + (e l : WittVector p _) * h) * unit_correction_factor p h (-e l) n := by
    intro l
    change 1 + ((1 + Y (some l) + (e l : WittVector p _) * h) * unit_correction_factor p h (-e l) n - 1) = _
    ring
  let c : ι → WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
    (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * (-(-1) ^ n)
  have hM : ∀ l, M' l = A' l + A' l * (h ^ n * c l) := by
    intro l
    have H_product_rule := witt_unit_product_identity h (e l) n
    have h_geom_sum := geom_sum_mul (1 - (-h) ^ n) ((e l).toNat + (-e l).toNat)
    have hneg : (-h) ^ n = (-1) ^ n * h ^ n := neg_pow h n
    simp only [M', A', c]
    rw [hη]
    have hB : ∃ B, B = WittVector.map C (x l) * (1 + Y (some l) +
        ((e l : ℤ) : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * h) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    rw [← hB]
    have hB' : WittVector.map C (x l) * unit_correction_factor p h (e l) n * ((1 + Y (some l) +
        ((e l : ℤ) : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) * h) *
          unit_correction_factor p h (-e l) n) = B * (unit_correction_factor p h (e l) n * unit_correction_factor p h (-e l) n) := by
      rw [hB]; ring
    rw [hB']
    linear_combination B * H_product_rule - B * h_geom_sum -
      B * (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * hneg
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have h_one_mem : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have h_submultiplicative : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  let ω : (tree_node_tree_pullback_submodule fun _ : Option ι => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  obtain ⟨h_sub_result, h_sub_result_4, -⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ h_one_mem h_submultiplicative
  have hC₁ : ring_like_structure_on_relation (p := p) Φ₁ ω := ⟨h_sub_result, h_sub_result_4⟩
  have hconst : ∀ s : WittVector p S, filtration_data_structure_module_map_teichmuller Φ₁ ω 0 (WittVector.map C s) := fun s =>
    witt_vector_valuation_map fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have house_one_le_one_house_function_and_theta_polynomials : filtration_data_structure_module_map_teichmuller Φ₁ ω 0 (1 : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) := by
    have := hconst 1
    rwa [map_one] at this
  let cross_ratio_field : Subring (WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) :=
    { carrier := {a | filtration_data_structure_module_map_teichmuller Φ₁ ω 0 a}
      zero_mem' := witt_filter_zero 0
      one_mem' := house_one_le_one_house_function_and_theta_polynomials
      add_mem' := fun ha hb => (hC₁.1 0 _ _ ha hb).1
      neg_mem' := fun ha => (hC₁.1 0 _ _ ha ha).2
      mul_mem' := fun ha hb => (hC₁.2 0 0 _ _ ha hb).congr (add_zero 0) }
  have h_conj_product : (0 : ℤ) ≤ Γ := Int.natCast_nonneg Γ
  have filtration_module_map : ∀ o, filtration_data_structure_module_map_teichmuller Φ₁ ω Γ (Y o) := fun o => witt_vector_valuation_base_case h_one_mem (fun _ => rfl) o
  have log_height_nonneg_5 : ∀ o, Y o ∈ cross_ratio_field := fun o => (filtration_module_map o).mono hΦ₁ h_conj_product
  have h_delta_nonneg_2 : (δ : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) ∈ cross_ratio_field := by
    have := hconst (δ : WittVector p S)
    rwa [map_natCast] at this
  have h_filtration_data : filtration_data_structure_module_map_teichmuller Φ₁ ω Γ h :=
    (hC₁.2 _ _ _ _ (hC₁.2 _ _ _ _ h_delta_nonneg_2 (hconst u₁)) (filtration_module_map none)).congr (by ring)
  have height_bound_with_discriminant_height_and_lattice_definitions : h ∈ cross_ratio_field := h_filtration_data.mono hΦ₁ h_conj_product
  have h_poly_coeff_nonneg : ∀ l, A' l ∈ cross_ratio_field := by
    intro l
    have he : ((e l : ℤ) : WittVector p (computable_with_exp_bound S fun _ : Option ι => m + 1)) ∈ cross_ratio_field := by
      have := hconst ((e l : ℤ) : WittVector p S)
      rwa [map_intCast] at this
    exact cross_ratio_field.mul_mem (hconst _) (cross_ratio_field.add_mem (cross_ratio_field.add_mem cross_ratio_field.one_mem (log_height_nonneg_5 _)) (cross_ratio_field.mul_mem he height_bound_with_discriminant_height_and_lattice_definitions))
  have hc0 : ∀ l, c l ∈ cross_ratio_field := fun l =>
    cross_ratio_field.mul_mem (cross_ratio_field.sum_mem fun i _ => cross_ratio_field.pow_mem (cross_ratio_field.sub_mem cross_ratio_field.one_mem
      (cross_ratio_field.pow_mem (cross_ratio_field.neg_mem height_bound_with_discriminant_height_and_lattice_definitions) n)) i) (cross_ratio_field.neg_mem (cross_ratio_field.pow_mem (cross_ratio_field.neg_mem cross_ratio_field.one_mem) n))
  have hE : ∀ l, ∀ j < m + 1, (A' l * (h ^ n * c l)).coeff j ∈ ideal_index_bound := by
    intro l j hj a ha
    have hg : filtration_data_structure_module_map_teichmuller Φ₁ ω (0 + ((n : ℤ) * Γ + 0)) (A' l * (h ^ n * c l)) :=
      hC₁.2 _ _ _ _ (h_poly_coeff_nonneg l) (hC₁.2 _ _ _ _ (filtration_data_structure_module_map_teichmuller.pow hC₁ house_one_le_one_house_function_and_theta_polynomials h_filtration_data n) (hc0 l))
    have hmem := hg j (by omega) a
    obtain ⟨hnn, -⟩ := conditional_submodule_membership hmem (Finsupp.mem_support_iff.1 ha)
    have hidx := index_equals_weight_witt_vector_valuation_filtration_3_2 (p := p) (κ := Option ι) (by omega : 2 * m ≤ Γ) a
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hjm : (j : ℤ) ≤ m := by omega
    have h_int_mul_le : (n : ℤ) * (2 * m + 2) ≤ n * Γ := by
      have := Nat.mul_le_mul_left n hΓ
      exact_mod_cast this
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hmn : (m : ℤ) ≤ m * n := by nlinarith
    have hX : (n : ℤ) ≤ n * Γ - 2 * j := by linarith
    have h_pow_bound_13 : (n : ℤ) * Γ - 2 * j ≤ (p : ℤ) ^ j * (n * Γ - 2 * j) := by
      nlinarith [mul_le_mul_of_nonneg_right hpj (by linarith : (0 : ℤ) ≤ n * Γ - 2 * j)]
    have hfin : (n : ℤ) ≤ index p m Γ a := by
      rw [hidx]
      have : Finsupp.weight ω a - (p : ℤ) ^ j * (0 + ((n : ℤ) * Γ + 0) - 2 * j) ≥ 0 := hnn
      simp only [zero_add, add_zero] at this
      linarith
    exact_mod_cast hfin
  have h_main_bound_3 : ∀ l, ψ (A' l) = ψ' (teichmuller_lift_component p m x u₁ e δ n l) := by
    intro l
    have h0 : ψ (A' l * (h ^ n * c l)) = ψ 0 :=
      (cast_zmod_eq_iff_dvd m ideal_index_bound).2 fun j hj => by simpa [WittVector.zero_coeff] using hE l j hj
    rw [hP, hM, map_add, h0, map_zero, add_zero]
  have hd := ev_diff_in_ideal ideal_index_bound A' (fun l => WittVector.map φ.toRingHom
    (teichmuller_lift_component p m x u₁ e δ n l)) Q h_main_bound_3
  by_contra kernel_nonzero
  have hs : I ∈ (ev K _ A' Q - ev K _ (fun l => WittVector.map φ.toRingHom
      (teichmuller_lift_component p m x u₁ e δ n l)) Q).support := by
    rw [MvPolynomial.mem_support_iff, coeff_sub]
    exact sub_ne_zero.2 kernel_nonzero
  have := hd I hs
  omega

end bounded_height_framework_2.witt_vector_valuation_filtration
