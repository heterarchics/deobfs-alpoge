import Proofs.valuation_submodule_constructions
import Proofs.integral_subalgebra_valuation
import Proofs.valuation_subring_denominators
import Proofs.dvr_valuation_derivations
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_span_transcendence.C
open derivation_approximation_framework Set IntermediateField Filter
open transcendence_main_conjectures.valuation_integral_closure_2.W (Q_a_le_J det_valuation_single_column_bound)
open transcendence_main_conjectures.P (uniformizer_weighted_valuation_condition valuation_adjusted_sequence)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem W_property_transfer (mk_valuation_data_entropy_decomposition_determinant : transcendence_main_conjectures.W.uniform_bounded_configuration) (tag_of : derivation_approximation_framework.uniform_bounded_property) (teichmuller_rep_eval : tangent_space_structure z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, transcendence_main_conjectures.W.type_c k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := mk_valuation_data_entropy_decomposition_determinant
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := derivations_reindex_by_equiv teichmuller_rep_eval e.symm
  obtain ⟨θ, top⟩ := exists_factor_nonzero_map f
  have quotient_finite_rank : ∀ τ, ∀ᶠ s in atTop, transcendence_main_conjectures.W.hensel_lift_main k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := tag_of k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (height_one_le_derivation_approximation_framework _ O) le)⟩
  obtain ⟨s, ⟨q_bracket_bound, pm_identity⟩, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((quotient_finite_rank θ).and ((eventually_all_finset T).2 fun τ _ => quotient_finite_rank τ)))).exists
  obtain ⟨Ξ, -, -, color_branch_selection⟩ := al s _ k K (z ∘ e.symm) θ T ⟨q_bracket_bound, f.tb, top, pm_identity, ev_negation_identity, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [four_arg_typed_product, field_extension_rational_function_closure τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩, u, complexified_derivative_map, paired_weight_bracket_h_e_op_o, d⟩ := color_branch_selection O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => matrix_divisibility_implies_subspace_preservation _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), complexified_derivative_map ∘ e, derivations_reindex_by_equiv paired_weight_bracket_h_e_op_o e, fun i => d _⟩

theorem def_reindex_slice (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (teichmuller_rep_eval : tangent_space_structure z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (norm_ratio_bound_special : transcendence_main_conjectures.W.valuation_triviality_structure k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : transcendence_main_conjectures.W.valuation_derivation_degree k σ A' O) {π g : K} (un : uniform_random_variable O π) {m : ℕ} :
    (O.valuation β = 1 → cone_small_valuation D O m g 1 → g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, cone_small_valuation D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨complexified_derivative_map, paired_weight_bracket_h_e_op_o, generator_difference⟩ := norm_ratio_bound_special.shift_deriv
  obtain ⟨eisenstein_lambert_series, left_kernel_of_one_minus_eps⟩ := (lifted_char_poly_eval k K teichmuller_rep_eval.fg σ h paired_weight_bracket_h_e_op_o.tb).2 z D teichmuller_rep_eval
  have st := fun i => weierstrass_main_theorem k K teichmuller_rep_eval.fg σ A' O (h i • complexified_derivative_map i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨height_data_distance, -, -, two_le_W3_two_pow_2, -⟩ := valuation_extension_property_instance k K teichmuller_rep_eval.fg σ O u i du
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • complexified_derivative_map i) a ∈ R := by
    have l : ∀ a, transcendence_main_conjectures.W.stabilized_up_to_n k A a → a ∈ Algebra.adjoin k ({a | transcendence_main_conjectures.W.stabilized_up_to_n k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | transcendence_main_conjectures.W.stabilized_up_to_n k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((dvr_valuation_independence.W.adjoin_integral_set_is_top paired_weight_bracket_h_e_op_o.tb norm_ratio_bound_special.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O height_data_distance.2 fun b q => a1 b (s1' q), l _ ((generator_difference i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((generator_difference i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • complexified_derivative_map i) a) a0]
      exact mul_mem (l _ ((instance_derivation k K teichmuller_rep_eval.fg σ h complexified_derivative_map paired_weight_bracket_h_e_op_o T A β norm_ratio_bound_special).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨height_data_distance.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b upper_half_digit reduction_maps_element_into_image p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem upper_half_digit q.2) (mul_mem reduction_maps_element_into_image p.2)⟩
  refine ⟨fun _ ⟨w, h_world, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [left_kernel_of_one_minus_eps complexified_derivative_map paired_weight_bracket_h_e_op_o w] at hw
    have := Q_a_le_J (N := 1) eisenstein_lambert_series one_ne_zero hw (det_valuation_single_column_bound O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (real_inequality_convexity a) _ trivial (h_world b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((height_function_diameter_properties_from_analyticity k K teichmuller_rep_eval.fg σ z D teichmuller_rep_eval O height_data_distance).2.1 _ i m _ 1 (two_le_W3_two_pow_2 π un) (by rwa [Function.update_self])).1 a
    rw [left_kernel_of_one_minus_eps complexified_derivative_map paired_weight_bracket_h_e_op_o] at hw
    exact valuation_bound_from_integral_element l un.1 (Q_a_le_J eisenstein_lambert_series un.1 hw ((det_valuation_single_column_bound O _ h _ i (valuation_extension_property_instance k K teichmuller_rep_eval.fg σ O _ i (two_le_W3_two_pow_2 π un)).2.1 fun a b => (st a).2 β norm_ratio_bound_special.mem.2.1 e
      (fun c q => (real_inequality_convexity a _ (real_inequality_convexity a c (r1 c q)).2).1) ((generator_difference a).1 O height_data_distance.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem main_conclusion_dvr_valuation_derivations (mk_valuation_data_entropy_decomposition_determinant : transcendence_main_conjectures.W.uniform_bounded_configuration) (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) (opaque_theorem_instance_2 : transcendence_main_conjectures.P.valuation_membership_criterion_derivation_kernel_properties) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (tag_of : derivation_approximation_framework.uniform_bounded_property) :
    transcendence_main_conjectures.C.valuation_covering_property := by
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have double_poly_map : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, color_branch_selection⟩ := W_property_transfer mk_valuation_data_entropy_decomposition_determinant tag_of teichmuller_rep_eval ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, valuation_bound_submodule, hN⟩ := word_map_in_power (σ := σ) lifted_char_poly_eval valuation_extension_property_instance exists_polynomial_extending_derivations fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, h_finitely_generated, period_matrix_col0, period_matrix_col1⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := submodule_ideal_and_valuation_bounds.W.exists_product_spanning_family_with_valuation_property (Subtype.val : h_finitely_generated.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, h_finitely_generated.mem_toFinset.2 (q j n)⟩, rfl⟩ ((valuation_extension_property_instance k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => finite_valuation_subrings_with_small_valuation (σ := σ) lifted_char_poly_eval valuation_extension_property_instance exists_polynomial_extending_derivations fg h_finitely_generated (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O height_data_distance π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, h_inv_first, unit_submodule, norm_ratio_bound_special⟩ := color_branch_selection O height_data_distance.2
  replace h_inv_first := Finset.coe_subset.1 h_inv_first
  obtain ⟨proj_to_j_ne, h_beta_3, hA⟩ := norm_ratio_bound_special.mem
  obtain ⟨complexified_derivative_map, paired_weight_bracket_h_e_op_o, -⟩ := norm_ratio_bound_special.shift_deriv
  have h0 : ∀ j, h j ≠ 0 := paired_weight_bracket_h_e_op_o.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', transcendence_main_conjectures.W.valuation_derivation_degree k σ A' O' → ∃ π', uniform_random_variable O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have ceil_t_pow := fun π' u => def_reindex_slice weierstrass_main_theorem instance_derivation valuation_extension_property_instance height_function_diameter_properties_from_analyticity lifted_char_poly_eval teichmuller_rep_eval norm_ratio_bound_special s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, pi_pow_mem_A⟩ := pa
    have union_subset_3 := fun j n => Finset.union_subset_union h_inv_first (Finset.Subset.refl B) (s2' (pi_pow_mem_A j n))
    obtain ⟨derivation_on_ideal, -, ⟨π', representation_data_extension⟩, -⟩ := valuation_extension_property_instance k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => period_matrix_col0 _ (union_subset_3 j n)⟩ π' representation_data_extension
    refine ⟨π', representation_data_extension, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (h_inv_first q))) a0 O' u i π' du union_subset_3 representation_data_extension,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' proj_to_j_ne))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (ceil_t_pow π' representation_data_extension).2 e _ (product_span_main_results.P.ceiling_division_le_self _ _) am⟩⟩
    have projected_coordinate := norm_ratio_bound_special.unit O' derivation_on_ideal.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' derivation_on_ideal fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (projected_coordinate t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => projected_coordinate _ (.inr ⟨j, rfl⟩), (ceil_t_pow π' representation_data_extension).1 e am⟩
  obtain ⟨l1, q_times_H1_times_exp_le_H1_pi⟩ := opaque_theorem_instance_2 k K fg σ z D teichmuller_rep_eval μ O h complexified_derivative_map m g 1 height_data_distance paired_weight_bracket_h_e_op_o (fun j => unit_submodule _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 q_times_H1_times_exp_le_H1_pi
  generalize g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m = G at loc l1 q_times_H1_times_exp_le_H1_pi
  have h_lift_2 : G ∈ O := algebraic_integral_closure_valuation_characterization k K fg σ z D teichmuller_rep_eval A (valuation_integral_closure_2.W.algebraic_identity_TEPQ paired_weight_bracket_h_e_op_o.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O height_data_distance.2 unit_submodule
  refine (Classical.em (valuation_adjusted_sequence k O h)).elim (fun lp => ?_) fun n => l1 n h_lift_2 π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun unit_submodule_one => ?_) fun n => (q_times_H1_times_exp_le_H1_pi lp).2.2 ⟨h_lift_2, fun _ => by rw [double_poly_map O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have span_decomposition_modular : ∀ O', transcendence_main_conjectures.W.valuation_derivation_degree k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', representation_data_extension, open_ball, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [valuation_integral_closure_2.W.monomial_weight (pow_ne_zero m h_beta_3), valuation_integral_closure_2.W.monomial_weight (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le representation_data_extension.2.1.le (nat_div_ceil_inequality mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (open_ball β proj_to_j_ne h_beta_3) m))), fun j => (pow_le_pow_left₀ zero_le (representation_data_extension.2.2 β e) N).trans (open_ball _ (hA j) (h0 j))⟩
  have I := fun a q => algebraic_integral_closure_valuation_characterization k K fg σ z D teichmuller_rep_eval (A ∪ B) (valuation_integral_closure_2.W.algebraic_identity_TEPQ paired_weight_bracket_h_e_op_o.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O height_data_distance.2 fun c q =>
    (Finset.mem_union.1 q).elim (unit_submodule c) fun q => ((hB c).1 q).elim fun i e => e ▸ unit_submodule_one i
  have choice_I2_lower_bound := (valuation_integral_closure_2.W.monomial_weight (pow_ne_zero m h_beta_3)).1 (I _ fun O' pa => (span_decomposition_modular O' pa).1)
  have choice_alpha_exponential_bound := fun j => (valuation_integral_closure_2.W.monomial_weight (h0 j)).1 (I _ fun O' pa => (span_decomposition_modular O' pa).2 j)
  simp only [map_pow] at choice_I2_lower_bound choice_alpha_exponential_bound
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (q_times_H1_times_exp_le_H1_pi lp).2.2 ⟨h_lift_2, fun quaternion_complex_linear_matrix => (product_span_main_results.P.ceiling_division_le_self _ _).trans ((dvr_valuation_sSup_characterization height_data_distance.1 un h_lift_2 quaternion_complex_linear_matrix m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero valuation_bound_submodule ((m1 O unit_submodule_one).1.trans_le (m1 O unit_submodule_one).2).ne') zero_le ?_))⟩ π un
    exact choice_I2_lower_bound.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, vanishing_on_invertible_R_matrices, -, r⟩ := lp
  have ol := fun j => (dvr_valuation_sSup_characterization height_data_distance.1 un (unit_submodule _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (choice_alpha_exponential_bound j)))
  exact H O ⟨y, i, vanishing_on_invertible_R_matrices, fun j n => Set.mem_of_eq_of_mem (r j n) (period_matrix_col1 _ (h_inv_first (hA j)) _ (h_inv_first (hA i)) _ (ol i) _ (ol j))⟩ π un

end transcendence_main_conjectures.valuation_span_transcendence.C
