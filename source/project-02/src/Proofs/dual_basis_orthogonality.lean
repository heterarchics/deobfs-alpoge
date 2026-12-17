import Proofs.approximation_pole_data
import Proofs.twisted_derivation_residue
import Proofs.iterated_derivation_lattice
import Proofs.lattice_reduction_core

namespace bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds

open Module lattice_reduction_core
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def has_dual_basis_condition (n : ℤ) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, dual_coefficient_map X n z P (neg_index_shift i) (e j) = if i = j then 1 else 0)

def has_full_dual_system (n : ℤ) (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) (z : valuation_subring_data_reduced_basis_valuation k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, has_dual_basis_condition X n P (z P) (e P)) ∧ main_system_property_lattice_reduction_core X n a D z N e q τ

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem coefficient_orthogonality (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) (X : Frame k F) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1)
    (n i l : ℤ) : dual_coefficient_map X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [dual_coefficient_map, mul_div_assoc, div_self (zpow_ne_zero n (X.frame_derivative_nonzero_at_root_reduced_basis_valuation cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem exists_dual_basis_n1 (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1) : ∃ e, has_dual_basis_condition X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, dual_coefficient_map X 1 z P (neg_index_shift i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.dual_height_monotonicity_statement k F X X.K {P} fun _ => z ^ neg_index_shift (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.valuation_ring_implies_base_2 k F q fun Q => by simpa using (frame_R_characterization cl).1 hq Q
      have := coefficient_orthogonality cl co X hz 1 (-1) (neg_index_shift (j + 1))
      rw [if_neg (by rw [neg_index_shift]; omega), dual_coefficient_map, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.h_frame_map_linearity k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, dual_coefficient_map X 1 z P l f = if l = neg_index_shift (j + 1) then 1 else 0 := fun l hl => by
      have := (valuation_coefficient_vanishing_iff X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← linear_map_apply_eq_eval_scaled_polynomial X co hz, map_sub, sub_eq_zero, linear_map_apply_eq_eval_scaled_polynomial, linear_map_apply_eq_eval_scaled_polynomial, coefficient_orthogonality cl co X hz] at this
    refine ⟨f, (frame_R_characterization cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (valuation_coefficient_vanishing_iff X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [neg_index_shift]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [neg_index_shift]; omega)]
      simp only [neg_index_shift, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem duality_shifted_index_formula (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) {n : ℤ} {z : valuation_subring_data_reduced_basis_valuation k F → F} (hz : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z P) = 1)
    {P : valuation_subring_data_reduced_basis_valuation k F} {e : ℕ → F} (he : has_dual_basis_condition X n P (z P) e) (j : ℕ) (Q : valuation_subring_data_reduced_basis_valuation k F) (i : ℕ) :
    dual_coefficient_map X n (z Q) Q (neg_index_shift i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (valuation_coefficient_vanishing_iff X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (frame_R_characterization cl).1 (he (j + 1)).1 Q) _
      (by rw [neg_index_shift]; omega)

theorem exists_global_dual_system_n1 (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) (la : has_derivative_axioms) (lo : has_compatible_deriv_val_axioms) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} {z : valuation_subring_data_reduced_basis_valuation k F → F} {N : ℕ} {e : valuation_subring_data_reduced_basis_valuation k F → ℕ → F}
    {q : Fin r → F} (ha : good_element_condition_growth_sequence_moments d a) (hp : valuation_height_bounds_2 a D z N) (he : ∀ P ∈ D, has_dual_basis_condition X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, main_system_property_lattice_reduction_core X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = twisted_derivation_apply_lattice_reduction_core X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X 1 (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X 1 a (q i)) • e x j := fun i => by
    have rational_to_real_matrix : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (frame_R_characterization cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (c : valuation_subring_data_reduced_basis_valuation k F → ℕ → k), P.upper_tail_sup (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.valuation_sum_of_each_ge cl.multiplicative_to_additive_valuation _ _ _ fun x hx => P.valuation_sum_of_each_ge cl.multiplicative_to_additive_valuation _ _ _ fun j _ => valuation_smul_right cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (frame_R_characterization cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((frame_R_characterization cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have derivation_pair_in_closure := (hp.1 P c).1
      have d0 := X.frame_derivative_nonzero_at_root_reduced_basis_valuation cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value P derivation_pair_in_closure
      have poly_f : dual_coefficient_map X 1 (z P) P (neg_index_shift 0) (twisted_derivation_apply_lattice_reduction_core X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, ackermann_bound_by_A, iterate_ack_four_le_ack_six, -, -, a_9_le_g_r, -⟩ := co k F X P _ derivation_pair_in_closure
        have h1 := (((lo k F X d _ (derivation_add_mul_preserves (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ derivation_pair_in_closure).2.1
          (Or.inl (by simp [d0])) _).1 ((a_9_le_g_r 1 0 _).1 (rational_to_real_matrix P))
        rw [dual_coefficient_map, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + node_image X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, iterate_ack_four_le_ack_six,
          (ackermann_bound_by_A _ _).1 h1 _ (by decide)]
        simp [neg_index_shift]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation ((valuation_coefficient_vanishing_iff X co derivation_pair_in_closure 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = neg_index_shift i' := ⟨(-l - 1).toNat, by rw [neg_index_shift]; omega⟩
      rw [← linear_map_apply_eq_eval_scaled_polynomial X co derivation_pair_in_closure, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then dual_coefficient_map X 1 (z P) P (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [poly_f], by simp [linear_map_apply_eq_eval_scaled_polynomial, h]], Finset.sum_ite_eq, linear_map_apply_eq_eval_scaled_polynomial]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (valuation_coefficient_vanishing_iff X co derivation_pair_in_closure 1 (-N) _).1 (P.val_mono_valuation_algebraic_properties_3 (by omega)
          ((((lo k F X d a ha).2 P _ derivation_pair_in_closure).1 N (hp.1 P c).2 _ _ (rational_to_real_matrix P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [neg_index_shift]
        omega
    · refine P.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.valuation_uniformizer_val cl.h_val_surjective)).2.1 (hp.2 P c) _).2 1 (by simpa using rational_to_real_matrix P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def unique_sigma_property : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ f (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) z N, D.Nonempty →
  valuation_height_bounds_2 (node_image X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, is_basis_of k q (X.R n 0) →
    has_full_dual_system X n (node_image X f) D z N q τ → τ = (quadratic_integer_function n : k) * σ

def derivation_extension_property_dual_basis_and_approximation : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (valuation_subring_data_reduced_basis_valuation k F)) z z'
  (N N' : ℕ), good_element_condition_growth_sequence_moments d a → valuation_height_bounds_2 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.to_fin_conversion (z' P) = 1) →
    valuation_height_bounds_2 a D' z' N' ∧ ∀ n (e e' : valuation_subring_data_reduced_basis_valuation k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', has_dual_basis_condition X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → main_system_property_lattice_reduction_core X n a D z N e q τ →
        main_system_property_lattice_reduction_core X n a D' z' N' e' q τ

def derivation_linearity_property : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (valuation_subring_data_reduced_basis_valuation k F)) z z' N N', good_element_condition_growth_sequence_moments d a → good_element_condition_growth_sequence_moments (u • d) a' → valuation_height_bounds_2 a D z N → valuation_height_bounds_2 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', is_basis_of k q (X.R n 0) →
      has_full_dual_system X n a D z N q τ → has_full_dual_system X n a' D' z' N' q τ' → τ' = u * τ + (quadratic_integer_function n : k) * σ

def matrix_determinant_shift_property : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, good_element_condition_growth_sequence_moments d a → (∀ P ∈ D, P.to_fin_conversion (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → has_full_dual_system X n a D z N q τ →
      has_full_dual_system X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open derivation_leibniz_residue_linearity in
theorem matrix_shift_implies_property : conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → derivation_matrix_trace_formula → matrix_determinant_shift_property := by
  intro _ hC left_kernel_of_one_minus_eps k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, height_bound_bilinear, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at height_bound_bilinear ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := residue_map_is_linear hC X x (hz x hx) n (neg_index_shift j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (residue_vanishes_on_R_n_0 hC X x (hz x hx) n j (hq l))
      simp only [hL, derivation_sum_levi X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • twisted_derivation_apply_lattice_reduction_core X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (height_bound_bilinear l)
    rw [hp, sum_smul_swap, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, derivation_sum_levi X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_smul_swap g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, left_kernel_of_one_minus_eps k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open iterated_derivation_properties in
theorem extension_implies_property : conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_compatible_deriv_val_axioms → derivation_extension_property_dual_basis_and_approximation := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift every_mv_polynomial_is_bounded hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.upper_tail_sup 0 (a (z' P)) := by
    intro P hP h_product_bound_6
    have hp := P.valuation_uniformizer_val hL.h_val_surjective
    refine (((hO k F X d a hlift).2 P P.frame_K_of_other_place hp).2.1 (every_mv_polynomial_is_bounded.2 P h_product_bound_6) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => every_mv_polynomial_is_bounded.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_product_bound_6 : P ∈ D
    · rw [hz P h_product_bound_6]
      exact P.val_mono_valuation_algebraic_properties_3 (by omega) (every_mv_polynomial_is_bounded.1 P h_product_bound_6).2
    · exact P.val_mono_valuation_algebraic_properties_3 (by omega) (hnew P hP h_product_bound_6)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.upper_tail_sup (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      dual_coefficient_map X n (z' P) P l (twisted_derivation_apply_lattice_reduction_core X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, independent_on_Z, -, -, -, gauss_valuation_on_polynomials, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_product_bound_6 : P ∈ D
    · simp only [h_product_bound_6, ↓reduceIte] at hl
      exact vanishing_of_low_order_coefficient X independent_on_Z gauss_valuation_on_polynomials ((h1 N (by rw [hz P h_product_bound_6]; exact (every_mv_polynomial_is_bounded.1 P h_product_bound_6).2) _ f hf).2 n) hl
    · simp only [h_product_bound_6, ↓reduceIte, Nat.cast_zero] at hl
      exact vanishing_of_low_order_coefficient X independent_on_Z gauss_valuation_on_polynomials (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_product_bound_6) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      dual_coefficient_map X n (z' P) P (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e' P j)) - P.basis_enum (z' P) 1 (a (z' P)) * ((neg_index_shift j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨bound_add_diophantine_approximation_bounds_7, -, hshift, hconst, independent_on_Z, -, -, -, gauss_valuation_on_polynomials, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, twisted_derivation_apply_lattice_reduction_core, neg_index_shift, ← linear_map_apply_eq_eval_scaled_polynomial X hC (hz' P hP)]
    have hreg := order_membership_of_orthogonal_family X (n := n) bound_add_diophantine_approximation_bounds_7 hshift hconst independent_on_Z gauss_valuation_on_polynomials hDz
      (e := fun l => if l = j then e' P j else z' P ^ neg_index_shift l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, coefficient_orthogonality hL hC X (hz' P hP), neg_index_shift, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ neg_index_shift j * X.D (z' P) ^ n) + z' P ^ neg_index_shift j * X.D (z' P) ^ n := by ring
    rw [hsplit, iterated_derivation_properties.iterated_derivation_additive_iterated_derivation_properties_3, generalized_iterated_derivation_additive X bound_add_diophantine_approximation_bounds_7, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (neg_index_shift j) (neg_index_shift j)]
    · simp
    · unfold neg_index_shift
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : valuation_subring_data_reduced_basis_valuation k F), P.upper_tail_sup (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.valuation_ring_membership k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := hτ
  unfold main_system_property_lattice_reduction_core trace_decomposition_lattice_reduction_core
  beta_reduce at hm1 exponential_inverse_for_level_two ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, exponential_inverse_for_level_two.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_power_eq_3 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_power_eq_3; unfold neg_index_shift; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold neg_index_shift; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (dual_coefficient_map X n (z x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e x j)) -
          x.basis_enum (z x) 1 (a (z x)) * ((neg_index_shift j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e' x j)) -
          x.basis_enum (z' x) 1 (a (z' x)) * ((neg_index_shift j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (dual_coefficient_map X n (z' x) x (neg_index_shift j) (twisted_derivation_apply_lattice_reduction_core X n a (e' x j)) -
          x.basis_enum (z' x) 1 (a (z' x)) * ((neg_index_shift j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_power_eq_3 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_power_eq_3)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem linearity_from_extension_and_uniqueness : conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → derivation_extension_property_dual_basis_and_approximation → unique_sigma_property → derivation_linearity_property := by
  intro cl co la en color_branch_selection k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd kernel_nonzero
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.to_fin_conversion (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, node_image X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (derivation_smul_preserves ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := color_branch_selection k F X f _ _ _ (kernel_nonzero.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', coroot_commutes_with_other_e, h'⟩ => ?_⟩
  have proj_omega_action : ∀ P ∈ D ∪ D', has_dual_basis_condition X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, coroot_commutes_with_other_e P (by simpa [c] using hP)]
  have int_to_mv_polynomial_map : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, double_poly_map⟩ := e1 n e _ r q τ (fun P h => if_pos h) proj_omega_action int_to_mv_polynomial_map h
  obtain ⟨m', h_mem_lattice, h_mem_lattice_2⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) proj_omega_action int_to_mv_polynomial_map h'
  have ap : ∀ g, node_image X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, twisted_derivation_apply_lattice_reduction_core X n (node_image X f) g = twisted_derivation_apply_lattice_reduction_core X n a' g + (-u) • twisted_derivation_apply_lattice_reduction_core X n a g := fun g => by
    simp only [twisted_derivation_apply_lattice_reduction_core, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, dual_coefficient_map X n (if P ∈ D then z P else z' P) P i (twisted_derivation_apply_lattice_reduction_core X n (node_image X f) g) = _ :=
    fun P hP i g => by rw [li, ← linear_map_apply_eq_eval_scaled_polynomial X co (hz P hP), map_add, map_smul, linear_map_apply_eq_eval_scaled_polynomial, linear_map_apply_eq_eval_scaled_polynomial, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, proj_omega_action, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_mem_lattice i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [double_poly_map, h_mem_lattice_2, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem unique_sigma_from_hypotheses (fl : trace_axioms) (interleaved_element_construction : graded_structure_axioms) (cc : graded_commutator_formula) (wi : witt_vector_over_Zp) :
    conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → graded_trace_decomposition → has_tangent_space_axioms → unique_sigma_property := by
  intro cl co la pointwise_eq_of_family_eq cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.char_zero_k
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : valuation_subring_data_reduced_basis_valuation k F → F, (∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.frame_K_of_other_place := by
    refine ⟨fun P => if P ∈ D then z P else P.frame_K_of_other_place, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.valuation_uniformizer_val cl.h_val_surjective
  let α : F → valuation_subring_data_reduced_basis_valuation k F → ℤ → k := fun g P i => P.basis_enum (z' P) i (g * X.D (z' P))
  refine ⟨(determinant_wronskian_lattice_reduction_core (α 1) (α (X.x * f)) + determinant_wronskian_lattice_reduction_core (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT cross_term_matrix using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using split_2.split la X n f g
  have coefficient_true_branch : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : trace_decomposition_lattice_reduction_core (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : valuation_subring_data_reduced_basis_valuation k F × ℕ →₀ k, ∃ g, ∀ y : valuation_subring_data_reduced_basis_valuation k F × ℕ, y.1 ∉ D.image id → Y.q_cross_term g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, frame_R_characterization cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have perm_cond_apply : ∀ P e, has_dual_basis_condition X 1 P (z' P) e → ∀ j, Y.q_cross_term (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [zeta_function_structure.dual_basis_finsupp_eval, hY, duality_shifted_index_formula X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := commutator_identity fl interleaved_element_construction cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show neg_index_shift (-l - 1).toNat = l by rw [neg_index_shift]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [neg_index_shift]; omega),
      fun P j => (exists_dual_basis_n1 X cl co (hz' P)).elim fun e he => ⟨_, perm_cond_apply P e he j⟩,
      fun x hx => perm_cond_apply x _ (hD x hx ▸ he x hx), ap'⟩ (cross_term_matrix f) (cross_term_matrix 1) (cross_term_matrix X.x) (cross_term_matrix (X.x * f)) sp coefficient_true_branch ta
    rw [show quadratic_integer_function 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := pointwise_eq_of_family_eq k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (cross_term_matrix f) (cross_term_matrix 1) (cross_term_matrix X.x) (cross_term_matrix (X.x * f)) sp (fun P i hi => coefficient_true_branch P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (frame_R_characterization cl).1 (he x hx j).1 P) _
        (by rw [neg_index_shift]; omega)

end bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds
