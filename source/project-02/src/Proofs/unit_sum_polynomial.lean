module
public import Proofs.torsion_annihilator_bound
public import Proofs.mahler_measure_primitive_poly
public import Proofs.prime_function_lower_bound
public import Proofs.valuation_poly_annihilation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.torsion_annihilator_degree_bounds
open Polynomial bounded_polynomial_transfer frobenius_rational_polynomial

theorem one_is_special : unit_sum_condition 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem special_mul {P Q : ℤ[X]} (hP : unit_sum_condition P) (hQ : unit_sum_condition Q) :
    unit_sum_condition (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem special_divisor {P Q : ℤ[X]} (hP : unit_sum_condition P) (hQ : Q ∣ P) : unit_sum_condition Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem special_nonzero {P : ℤ[X]} (hP : unit_sum_condition P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem special_list_prod (l : List ℤ[X]) (h : ∀ P ∈ l, unit_sum_condition P) : unit_sum_condition l.prod := by
  induction l with
  | nil => exact one_is_special
  | cons P l ih =>
    rw [List.prod_cons]
    exact special_mul (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem divisible_by_nonzero_integer {W : Type} [AddCommGroup W] (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := gauss_valuation_on_polynomials R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def MainHypothesis (g : ℕ) (P : ℤ[X]) : Prop :=
  unit_sum_condition P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : coordinate_function_structure law V)

omit [IsAlgClosed κ] in
theorem irreducible_annihilator_divides_expand (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (h_forall_b_y : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, scaled_la_minus_delta, hka, ha⟩ := scalar_mul_coefficient_integrality a'
  obtain ⟨b, index_degree, diophantine_approximation_property_holds_integral_extension_auto, hb⟩ := scalar_mul_coefficient_integrality b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C index_degree * a) + expand ℤ J ψ * (C scaled_la_minus_delta * b) = C (scaled_la_minus_delta * index_degree) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ scaled_la_minus_delta) * C (Int.castRingHom ℚ index_degree)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := divisible_by_nonzero_integer gauss_valuation_on_polynomials (mul_ne_zero hka diophantine_approximation_property_holds_integral_extension_auto) w
    refine ⟨φ (aeval s (C scaled_la_minus_delta * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [aeval_commutes_with_module_hom s π φ hφ (C index_degree * a) w', h_forall_b_y, zero_add, aeval_commutes_with_module_hom s π φ hφ (C scaled_la_minus_delta * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← aeval_commutes_with_module_hom s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem annihilator_image_dimension_drop (total_coeff_degree : bounded_degree_span_2) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W))
    (bound_helper : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (h_forall_b_y : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (kernel_nonzero : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := order_bound_from_dim_reduction c total_coeff_degree φ
  obtain ⟨M, omega1_relation, hM⟩ := polynomial_aeval_height_bound c π hπ
  obtain ⟨CK, hck_bound, hCK⟩ := hM F₀.natDegree
  set e := ∑ i ∈ F₀.support, (F₀.coeff i).natAbs
  have he : ∀ i, |F₀.coeff i| < 2 ^ e := by
    intro i
    have h1 : (F₀.coeff i).natAbs ≤ e := by
      by_cases hi : i ∈ F₀.support
      · exact Finset.single_le_sum (f := fun i => (F₀.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
      · rw [notMem_support_iff.1 hi]
        simp
    have h2 : (F₀.coeff i).natAbs < 2 ^ e := h1.trans_lt Nat.lt_two_pow_self
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hD : 0 < CK * M ^ e := Nat.mul_pos hck_bound (pow_pos omega1_relation _)
  obtain ⟨l, b, w₀, hl, -, -, add_order_eq_n⟩ := prime_power_torsion_witness ((aeval π Q).toAddMonoidHom.comp φ) bound_helper kernel_nonzero
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := gauss_valuation_on_polynomials (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (aeval_commutes_with_module_hom s π φ hφ Q w).symm⟩ (h_forall_b_y w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (add_order_eq_n k w hw)
theorem evaluation_of_sl2_at_point (total_coeff_degree : bounded_degree_span_2) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (analyticity_hyp : law_total_degree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W))
    (bound_helper : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {composite_bound_approximation_framework : ℕ}
    (h_extend_w : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ composite_bound_approximation_framework * m ^ g) (h : ℤ[X])
    (kernel_nonzero : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], MainHypothesis g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have h_g1_commutes_pi : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact aeval_commutes_with_module_hom π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := kernel_nonzero
  have hex : ∃ k, ∃ F : ℤ[X], unit_sum_condition F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, h_nested_poly_bounded⟩ :=
      nonzero_polynomial_special_annihilation (degree_bound_implies_nonzero_annihilation_alias total_coeff_degree) κ r n law V c q π hq hπ W s g₁ h_g1_commutes_pi gauss_valuation_on_polynomials bound_helper hfin
    exact ⟨_, F, hF, rfl, h_nested_poly_bounded⟩
  obtain ⟨analytic_growth_bounds, h_measurable_2, h_tangent_spec, h_find_spec_2⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ G : ℤ[X], unit_sum_condition G → (∀ w, aeval π G (g₁ w) = 0) → analytic_growth_bounds.natDegree ≤ G.natDegree :=
    fun G hG h_poly_weight_bounded => by rw [h_tangent_spec]; exact Nat.find_min' hex ⟨G, hG, rfl, h_poly_weight_bounded⟩
  have h_tangent_ne_zero : analytic_growth_bounds ≠ 0 := special_nonzero h_measurable_2
  have total_degree_nonneg : analytic_growth_bounds.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact h_tangent_ne_zero (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := divisible_by_nonzero_integer gauss_valuation_on_polynomials ha0 w₁
    apply hw₁
    have h1 := h_find_spec_2 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have h_not_unit_3 : ¬ IsUnit analytic_growth_bounds.primPart := fun hu =>
    total_degree_nonneg (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, h_irreducible_factor, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor h_not_unit_3 (isPrimitive_primPart analytic_growth_bounds).ne_zero
  have h_nat_degree_ne_zero : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact h_irreducible_factor.not_isUnit (isUnit_C.2 (isPrimitive_primPart analytic_growth_bounds p ⟨Q', hQ'⟩))
  have h_is_primitive : F₀.IsPrimitive := h_irreducible_factor.isPrimitive h_nat_degree_ne_zero
  set Q := C analytic_growth_bounds.content * Q'
  have affine_theta_formula : analytic_growth_bounds = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart analytic_growth_bounds, hQ']
    ring
  have h_log_height_nonneg_2 : Q ≠ 0 := fun h0 => h_tangent_ne_zero (by rw [affine_theta_formula, h0, mul_zero])
  have h_aeval_bound_2 : Q.natDegree < analytic_growth_bounds.natDegree := by
    rw [affine_theta_formula, natDegree_mul h_is_primitive.ne_zero h_log_height_nonneg_2]
    omega
  have hQp : unit_sum_condition Q := special_divisor h_measurable_2 ⟨F₀, by rw [affine_theta_formula, mul_comm]⟩
  have unit_sum_cond : unit_sum_condition F₀ := special_divisor h_measurable_2 ⟨Q, affine_theta_formula⟩
  have h_q_ne_bot : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (exists_orthogonal_nilpotent_element Q hQp hz) (not_le.2 h_aeval_bound_2)
  have h_forall_b_y : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← affine_theta_formula]
    exact h_find_spec_2 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have g2_commutes : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [h_g1_commutes_pi]
    exact aeval_commutes_with_module_hom π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := torsion_annihilator_polynomial_existence c total_coeff_degree hq hrq analyticity_hyp π hπ s g₂ g2_commutes gauss_valuation_on_polynomials bound_helper hfin h_extend_w h_q_ne_bot
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact h_is_primitive.irreducible_iff_irreducible_map_fraction_map.1 h_irreducible_factor
  obtain ⟨hd, hM⟩ := mahler_measure_bound_from_expansion_divisibility h_is_primitive fun J left_kernel_of_one_minus_eps => by
    obtain ⟨ψ, psi_zero_eq, h_diff_on_ball_3, h_compact_support_2, hψ⟩ := hC₀ J left_kernel_of_one_minus_eps
    exact ⟨ψ, psi_zero_eq, h_diff_on_ball_3, h_compact_support_2, irreducible_annihilator_divides_expand c π s g₂ g2_commutes gauss_valuation_on_polynomials hirr h_forall_b_y hψ⟩
  refine ⟨F₀, ⟨unit_sum_cond, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact annihilator_image_dimension_drop c total_coeff_degree π hπ s g₁ h_g1_commutes_pi gauss_valuation_on_polynomials bound_helper F₀ Q h_forall_b_y h_q_ne_bot

theorem lift_existence_of_special_elements (total_coeff_degree : bounded_degree_span_2) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (analyticity_hyp : law_total_degree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W))
    (bound_helper : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {composite_bound_approximation_framework : ℕ}
    (h_extend_w : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ composite_bound_approximation_framework * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, MainHypothesis g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', MainHypothesis g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := evaluation_of_sl2_at_point c total_coeff_degree hq hrq analyticity_hyp π hπ s f hf gauss_valuation_on_polynomials bound_helper hfin h_extend_w l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := evaluation_of_sl2_at_point c total_coeff_degree hq hrq analyticity_hyp π hπ s f hf gauss_valuation_on_polynomials bound_helper hfin h_extend_w l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem pair_size_bound (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end valuation_height_bounds_3.derivation_height_main.torsion_annihilator_degree_bounds

namespace valuation_height_bounds_3.derivation_height_main
open Polynomial torsion_annihilator_degree_bounds

theorem main_result_178 : torsion_annihilator_degree_bounds := by
  intro total_coeff_degree G G' left_kernel_of_one_minus_eps g κ _ _ r n law V _ c q π hq hrq h_total_coeff_5 hπ W _ s f hf gauss_valuation_on_polynomials bound_helper hfin ⟨composite_bound_approximation_framework, h_extend_w⟩
  have analyticity_hyp : bounded_polynomial_transfer.law_total_degree law ≤ g := Finset.sup_le fun p _ => h_total_coeff_5 p.1 p.2
  obtain ⟨l, hl, hlen, h_forall_b_y⟩ := lift_existence_of_special_elements c total_coeff_degree hq hrq analyticity_hyp π hπ s f hf gauss_valuation_on_polynomials bound_helper hfin h_extend_w (r + 1) []
    (by simp) (pair_size_bound c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, h_deg⟩ := product_degree_and_coeff_bound_torsion_annihilator_degree_bounds l hg fun P hP => (hl P hP).2
  obtain ⟨matrix_j_def, height_sum_bound_3⟩ := lower_bound_on_prime_function left_kernel_of_one_minus_eps g
  exact ⟨l.prod, special_list_prod l fun P hP => (hl P hP).1, ⟨hd.trans matrix_j_def, fun i => (h_deg i).trans height_sum_bound_3⟩,
    h_forall_b_y⟩

end valuation_height_bounds_3.derivation_height_main
