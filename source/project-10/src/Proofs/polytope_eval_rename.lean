module
public import Proofs.auxiliary_data_specialization

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_implications.Core

namespace sieve_polytope_evaluation

theorem membership_monotone_in_upper_bound {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem height_equality_via_matrix_invertibility {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : uniform_shift_bound_section_bundle_quotient κ m J t) (hκ : κ ≤ κ') :
    uniform_shift_bound_section_bundle_quotient κ' m J t := by
  obtain ⟨H, hH, ⟨total_coeff_degree, co_intertwining⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans hκ, co_intertwining⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem witt_polynomial_rename_compat {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (mv_eval_with_integer_and_ring_vars c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      mv_eval_with_integer_and_ring_vars c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [mv_eval_with_integer_and_ring_vars]
  · rintro (g | i) <;> simp [mv_eval_with_integer_and_ring_vars]

theorem poly_eval_rename_inl {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_mod_p c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      eval_mod_p c (fun i => x (e i)) Θ a := by
  rw [eval_mod_p, Polynomial.eval₂_map, witt_polynomial_rename_compat, eval_mod_p]

theorem map_rename_eval_commute {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (mv_eval_with_integer_and_ring_vars c x) = a.map (mv_eval_with_integer_and_ring_vars c fun i => x (e i)) := by
  rw [Polynomial.map_map, witt_polynomial_rename_compat]

theorem poly_eval_zero {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : eval_mod_p c x Θ 0 = 0 := by
  simp [eval_mod_p]

theorem mv_polynomial_eval_commute_cast {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mv_eval_with_integer_and_ring_vars c (fun i => ((t i : ℚ) : L)) P = ((mv_eval_with_integer_and_ring_vars c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (mv_eval_with_integer_and_ring_vars c t) = mv_eval_with_integer_and_ring_vars c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mv_eval_with_integer_and_ring_vars]
    · rintro (g | i) <;> simp [mv_eval_with_integer_and_ring_vars]
  exact (RingHom.congr_fun h P).symm

theorem zpow_split {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem padic_val_nonneg_from_integer_relation {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (boolean_component_weight : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    simp [boolean_component_weight, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast norm_nonneg_z) (by exact_mod_cast boolean_component_weight), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem sum_log_primes_dividing_v_bound (hM : prime_factorization_bound_property) {v : ℤ} (boolean_component_weight : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ negation_vector v := by
  obtain ⟨Ps', -, boolean_weight_sum, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) boolean_component_weight (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (boolean_weight_sum q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr boolean_component_weight) (Int.natCast_dvd.mp ((boolean_weight_sum q).mp hq))
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) nonvanishing_log_representation

theorem sieve_transfer_property {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : auxiliary_structure_system_frame γ s Φ B} {𝒜 : auxiliary_data_type γ Φ B s A}
    (h : auxiliary_data_valid 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.representable cp) : 𝒜.representable cp := by
  obtain ⟨-, hW, hnone, hsome, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  intro S _ x Θ hD h_w_nonneg
  obtain ⟨hD', -⟩ := homogeneous_form_eval_diophantine_approximation_main_2 cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, poly_eval_rename_inl] at h_w_nonneg
  obtain ⟨homogeneous_poly_deriv_at_zero, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * eval_mod_p cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl h_w_nonneg
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, poly_eval_rename_inl]
    exact homogeneous_poly_deriv_at_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, poly_eval_zero]
      simp [eval_mod_p]
    · rw [(hsome f i).1, (hsome f i).2, poly_eval_rename_inl, poly_eval_rename_inl]
      exact (hinv _).2

theorem sieve_factorization_and_divisibility {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : auxiliary_structure_system_frame γ s Φ B} {𝒜 : auxiliary_data_type γ Φ B s A}
    (h : auxiliary_data_valid 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : index_tuple B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : mv_eval_with_integer_and_ring_vars cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : index_tuple B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.index_tuple_exponent i + f.sqrt_expression_nr) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.index_tuple_exponent i))) →
      (∀ i, P (𝒜.evaluate_y_over_D cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.evaluate_over_D cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.evaluate_be_over_D cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.lattice_elem_from_scalars f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.index_tuple_weight_bound l c W) ∧
    𝒜.a2_2 cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.a2_2 cp (Sum.elim t a) ϑ f (some i) = mv_eval_with_integer_and_ring_vars cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  obtain ⟨hD, hf⟩ := homogeneous_form_eval_diophantine_approximation_main_2 cp L (polynomial_data_structure.scaled_base_point (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : mv_eval_with_integer_and_ring_vars cp (polynomial_data_structure.scaled_base_point (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [polynomial_data_structure.scaled_base_point, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy hD0
  have hxi : ∀ i, 𝒜.a2_2 cp (Sum.elim t a) ϑ f (some i) = eval_mod_p cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [polynomial_data_structure.a2_2, (hsome f i).2, poly_eval_rename_inl]
    rfl
  have hy1 : ∀ y, 𝒜.evaluate_y_over_D cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [polynomial_data_structure.evaluate_y_over_D, polynomial_data_structure.scaled_base_point, auxiliary_structure_system_frame.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.evaluate_y_over_D cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [polynomial_data_structure.evaluate_y_over_D, polynomial_data_structure.scaled_base_point]
    rw [div_eq_iff hD0, h2]
    ring
  have h_recursion_snd : ∀ i, 𝒜.evaluate_y_over_D cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.index_tuple_exponent i + f.sqrt_expression_nr) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [polynomial_data_structure.evaluate_y_over_D, polynomial_data_structure.scaled_base_point, auxiliary_structure_system_frame.val]
    rw [zpow_split hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have coordinate_satisfies_H : 𝒜.evaluate_over_D cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [polynomial_data_structure.evaluate_over_D, polynomial_data_structure.a2_2, (hnone f).2, poly_eval_zero, polynomial_data_structure.scaled_base_point]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.evaluate_over_D cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.index_tuple_exponent i) := by
    intro i
    rw [polynomial_data_structure.evaluate_over_D, hxi]
    simp only [polynomial_data_structure.scaled_base_point, auxiliary_structure_system_frame.val]
    rw [zpow_split hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination reduction_coordinate_height_dichotomy i (eval_mod_p cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [h_recursion_snd]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [coordinate_satisfies_H]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [polynomial_data_structure.evaluate_be_over_D, polynomial_data_structure.scaled_base_point, auxiliary_structure_system_frame.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [polynomial_data_structure.a2_2, (hnone f).2, poly_eval_zero]
  · rw [hxi, auxiliary_structure_system_frame.val]
    field_simp

theorem key_inequality_for_sieve_bound (J X j_2 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (j_squared_eq_neg_one : 0 ≤ J)
    (h_det_norm_lower_bound : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * j_2 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (j_2 + (dg : ℝ) ^ 2) := by
  have transition_matrix_existence : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h_inv_k_le_h_j : (k : ℝ) * (J / k) = J := by field_simp
  have h_le_bound : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have h_compat : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [h_inv_k_le_h_j]
          ring
  have div_le_self_2 : J / k' ≤ J := div_le_self j_squared_eq_neg_one (by exact_mod_cast hk')
  have hA : (A : ℝ) * (j_2 + (dg : ℝ) ^ 2) = A * j_2 + A * dg ^ 2 := by ring
  linarith

end sieve_polytope_evaluation

open sieve_polytope_evaluation in
theorem alternative_implication_chain_result_witt_coefficient_bounds : alternative_implication_chain_witt_coefficient_bounds := by
  intro h_le_sup_left hCF main_implication_2 intro_hypothesis_3 hM h_entropy_bound_5
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, h_intro_3⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, h_intro_54⟩ := main_implication_2 γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with main_theorem_assembly_3
  obtain ⟨C, exists_bound_x⟩ := h_entropy_bound_5 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have h_w_nonneg : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 h_inf_eq h𝒜 using fun proper_subgroup_existence : index_tuple B s A => h_le_sup_left γ Φ B s A l c W D₀ 𝓜 proper_subgroup_existence
  have nat_degree_preserved : ∀ proper_subgroup_existence, (𝒜 proper_subgroup_existence).W.natDegree ≤ dg := by
    intro proper_subgroup_existence
    obtain ⟨-, h_t_prop, -, -, -⟩ := h𝒜 proper_subgroup_existence
    rw [h_t_prop]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have h_degree_preserved : ∀ proper_subgroup_existence f i, ((𝒜 proper_subgroup_existence).substitution_preserves_property f i).natDegree ≤ dg := by
    intro proper_subgroup_existence f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 proper_subgroup_existence
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose proper_subgroup_witness h_kappa_2 using fun proper_subgroup_existence => exists_bound_x γ (Fin s) (index_tuple B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (index_tuple B s A) (𝒜 proper_subgroup_existence) (4 * W) k' (by omega) (nat_degree_preserved proper_subgroup_existence) (h_degree_preserved proper_subgroup_existence)
  refine ⟨∑ proper_subgroup_existence, proper_subgroup_witness proper_subgroup_existence, fun m => ?_⟩
  choose h_quasi_choice quasi_parallelogram_law hbound_2 using fun proper_subgroup_existence => h_kappa_2 proper_subgroup_existence m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ proper_subgroup_existence, h_quasi_choice proper_subgroup_existence, A + 1 + ∑ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence, ?_⟩
  intro J cp t E left_kernel_of_one_minus_eps hQ h_c_param ht hdl hsep hE h_adjoin_le_q L _ _ _ ϑ w β τ βi hcard h_extra_9 h_extra_40 eval_nonzero_2 hw cl_plus_aj_bound
  have ring_equiv_mul_div_identity : ∀ x : ℤ, 0 ≤ negation_vector x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_j_le_integral : ∀ proper_subgroup_existence, h_quasi_choice proper_subgroup_existence ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ proper_subgroup_existence, h_quasi_choice proper_subgroup_existence := fun proper_subgroup_existence =>
    (Finset.single_le_sum (f := h_quasi_choice) (fun _ _ => Nat.zero_le _) (Finset.mem_univ proper_subgroup_existence)).trans (Nat.le_add_left _ _)
  have prime_le_pb : ∀ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence ≤ A + 1 + ∑ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence := fun proper_subgroup_existence =>
    (Finset.single_le_sum (f := quasi_parallelogram_law) (fun _ _ => Nat.zero_le _) (Finset.mem_univ proper_subgroup_existence)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    push_cast
    have : (0 : ℝ) ≤ ∑ proper_subgroup_existence, (h_quasi_choice proper_subgroup_existence : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have h_j1_nonneg : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have h_det_norm_lower_bound : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have h_q_plus_one_bound : (1 : ℝ) ≤ ((A + 1 + ∑ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence by omega)
  have h_aeval_eq_3 : (A : ℝ) ≤ ((A + 1 + ∑ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ proper_subgroup_existence, quasi_parallelogram_law proper_subgroup_existence by omega)
  have negation_vector_bound_2 : ∀ g, negation_vector (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_q_plus_one_bound (ring_equiv_mul_div_identity (cp g))) (hQ g)
  have h_le_sup_left : (A : ℝ) * negation_vector E ≤ J := (mul_le_mul_of_nonneg_right h_aeval_eq_3 (ring_equiv_mul_div_identity E)).trans h_adjoin_le_q
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have mul_le_mul_right_6 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have k_prime_lower_bound : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have mv_eval_nonzero : mv_eval_with_integer_and_ring_vars cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [mv_polynomial_eval_commute_cast]
    exact_mod_cast hdl
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := h_c_param L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr mv_eval_nonzero) eval_nonzero_2 (fun f => by rw [auxiliary_structure_system_frame.val]; field_simp)
  have h_val_ne_zero : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, cons_le_sum_pairs, h_vec_mul_zero, h_gen_integral⟩ := h_intro_54 J cp t L ϑ hJ₁ negation_vector_bound_2 h_c_param ht hdl eval_nonzero_2
  obtain ⟨a, Ps, cls, proper_subgroup_existence, ha, hPs, aeval_gen_zero, hfi, hineq⟩ := intro_hypothesis_3 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.lattice_elem_from_scalars w β τ βi v E ((C₁ : ℝ) * J) hs h_w_nonneg le_rfl cons_le_sum_pairs hE h_vec_mul_zero
    (fun y => ⟨(hinv y).1, (h_gen_integral y).1, (h_gen_integral y).2 τ⟩) hw
  beta_reduce at aeval_gen_zero hfi hineq
  obtain ⟨h_basis_ext, h_t_prop, hnone, hsome, -⟩ := h𝒜 proper_subgroup_existence
  have h_intro_var_25 := fun f => sieve_factorization_and_divisibility (h𝒜 proper_subgroup_existence) cp t a ϑ mv_eval_nonzero (fun n => (ha n).1) f
  have hif : ∀ f : index_tuple B s A, (if (𝒜 proper_subgroup_existence).holds_scheme_height_bounds f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 proper_subgroup_existence).holds_scheme_height_bounds f
    · simp [(h_basis_ext f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_basis_ext f).mpr h0] at hb
      simp [this]
  refine height_equality_via_matrix_invertibility (hbound_2 proper_subgroup_existence J cp (Sum.elim t a) 1 ?_ ?_ (sieve_transfer_property (h𝒜 proper_subgroup_existence) h_c_param) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := proper_subgroup_witness) (fun _ _ => Nat.zero_le _) (Finset.mem_univ proper_subgroup_existence))
  · exact (by exact_mod_cast h_j_le_integral proper_subgroup_existence : (h_quasi_choice proper_subgroup_existence : ℝ) ≤ _).trans left_kernel_of_one_minus_eps
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast prime_le_pb proper_subgroup_existence) (ring_equiv_mul_div_identity _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' j_squared_eq_neg_one)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right k_prime_lower_bound j_squared_eq_neg_one
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h𝒜 proper_subgroup_existence
    obtain ⟨hD, -⟩ := homogeneous_form_eval_diophantine_approximation_main_2 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, map_rename_eval_commute]
      exact hsep _
  · exact (le_of_eq (by simp [negation_vector] : negation_vector 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) j_squared_eq_neg_one)
  · rw [h_t_prop, map_rename_eval_commute]
    exact h_extra_9
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, map_rename_eval_commute]
      exact h_extra_40 _
  · rw [h_t_prop, poly_eval_rename_inl]
    exact eval_nonzero_2
  · intro f
    rw [(h_intro_var_25 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_val_ne_zero _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_gen_integral (𝓜.fr 𝓜.root i)).1
      rw [bounded_integral_power_and_root i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_nonneg_from_integer_relation cons_le_sum_pairs (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (sum_log_primes_dividing_v_bound hM cons_le_sum_pairs hPs).trans (h_vec_mul_zero.trans (mul_le_mul_of_nonneg_right mul_le_mul_right_6 j_squared_eq_neg_one))
  · intro q hq
    obtain ⟨hβ, evaluate_at_infty, h_move_eq_2⟩ := aeval_gen_zero q hq
    have hyz := (h_intro_var_25 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) evaluate_at_infty
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, h_k_exists⟩ := h_move_eq_2 ((h_basis_ext (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_intro_var_25 (cls q)).2.2.1, map_zero]
    · rw [(h_intro_var_25 (cls q)).2.2.2 j, hβ, mv_polynomial_eval_commute_cast, map_mul, map_ratCast, (hw q).2 h_k_exists j g hg]
  · rw [h_inf_eq proper_subgroup_existence]
    intro i
    have hn := ((h_intro_var_25 proper_subgroup_existence).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact j_squared_eq_neg_one
  · rw [h_inf_eq proper_subgroup_existence]
    intro i
    have hn := ((h_intro_var_25 proper_subgroup_existence).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact j_squared_eq_neg_one
  · rw [h_inf_eq proper_subgroup_existence]
    simp only [fun f => (h_intro_var_25 f).2.1, hif]
    refine le_trans ?_ hineq
    exact key_inequality_for_sieve_bound J _ (negation_vector E) k k' l D₀ c s C₁ W A dg hk hl (by omega) j_squared_eq_neg_one h_det_norm_lower_bound h_le_sup_left cl_plus_aj_bound
  · intro p _ hp _
    obtain ⟨Q₀, R, h_log_height_nonneg, h_aeval_bound, hR⟩ := h_intro_3 l A (𝒜 proper_subgroup_existence) (h𝒜 proper_subgroup_existence) cp h_c_param p (by omega) (by omega)
    refine ⟨Q₀, R, h_log_height_nonneg, membership_monotone_in_upper_bound h_aeval_bound (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨membership_monotone_in_upper_bound (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
