import Proofs.submodule_height_bounds
import Proofs.operator_norm_bounds
import Proofs.adjugate_matrix_idempotent
import Proofs.arc_relation_property

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem le_H_plus_one_times_pi : F.gram_matrix_determinant := main_result_assembly_simultaneous_diagonalization_lie lie_algebra_property_instance lie_instance arc_relation_property_instance eventual_algebraicity_holds
theorem existence_bounded_trace_element {V : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} {t t' : vec_2 D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -fixed_subfield_def D (int_to_rat_coe (cast_vec_int_to_rat t')) x) (h : D.compatible_tau_lie V y)
    (m : cast_vec_int_to_rat t ∈ V) (o : ∀ x ∈ V, (cast_vec_int_to_rat t' - cast_vec_int_to_rat t) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.shifted_set V y, root_data_structure D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := le_H_plus_one_times_pi D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := adjoint_kernel_and_exponential_coordinate_bounds.sum_deriv_f_eval D t' V y N v pr h pj
  have k : (N : ℚ) • cast_vec_int_to_rat t = cast_vec_int_to_rat (v *ᵥ t') := sub_eq_zero.1 (bounded_lattice_approximation.lie_module_property h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem existence_of_commuting_projection (t₀ : vec_2 D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.compatible_tau_lie V y → bounded_rational_submodule V B → ∃ (l : ℤ) (w : vec_2 D.n ℤ), 0 < l ∧ cast_vec_int_to_rat w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • cast_vec_int_to_rat t₀ - cast_vec_int_to_rat w) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := equiv_extension_pointwise_iff (D.n + 1)
  obtain ⟨b, hb⟩ := predicate_monotone_in_radius_v2 D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (transpose_relation D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |transpose_relation D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := polynomial_nat_bounded_by_power (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : nat_le_mul_class (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (dot_product (transpose_relation D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (cast_vec_int_to_rat t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (transpose_relation D.L ℚ *ᵥ x) (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : vec_2 (D.n + 1) ℚ) (r : ℤ) (s : vec_2 D.n ℤ), p ⬝ᵥ cast_vec_int_to_rat (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ cast_vec_int_to_rat s :=
    fun p r s => Fin.sum_univ_succ _
  have star_pair_index : ∀ {n} (u : vec_2 n ℤ), cast_vec_int_to_rat (-u) = -cast_vec_int_to_rat u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : vec_2 (D.n + 1) ℚ) (s : vec_2 D.n ℤ), p ⬝ᵥ cast_vec_int_to_rat (Fin.cons (t₀ ⬝ᵥ transpose_relation D.L ℤ *ᵥ s) (-(transpose_relation D.L ℤ *ᵥ s))) =
      (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ) ⬝ᵥ transpose_relation D.L ℚ *ᵥ cast_vec_int_to_rat s := fun p s => by
    have val_D_L : transpose_relation D.L ℚ *ᵥ cast_vec_int_to_rat s = cast_vec_int_to_rat (transpose_relation D.L ℤ *ᵥ s) := (embedding_mul_vec _ _).symm
    have determinant_nat_abs : ∀ u : vec_2 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = cast_vec_int_to_rat t₀ ⬝ᵥ cast_vec_int_to_rat u := fun u => by simp [dotProduct, cast_vec_int_to_rat]
    rw [e0, val_D_L, determinant_nat_abs, star_pair_index, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have swap_flag := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ transpose_relation D.L ℤ *ᵥ s) (-(transpose_relation D.L ℤ *ᵥ s))) '' {a | cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(transpose_relation D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => extract_witness_from_existential_bounded_field_degree_framework (K1 i) q.2
      exact Fin.cases ((extract_witness_from_existential_bounded_field_degree_framework K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      lift_equiv (W := (dot_product (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ)).comap (transpose_relation D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, triangular_action_conditions, d⟩, -⟩ := le_H_plus_one_times_pi D V y h
  obtain ⟨u, u1, double_submodule_via_product⟩ := d t₀
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ : ∃ p : vec_2 (D.n + 1) ℤ, cast_vec_int_to_rat p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 triangular_action_conditions.ne' : (N : ℚ) ≠ 0) (lift_equiv (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) swap_flag
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (cast_vec_int_to_rat u))).2 ⟨u1, double_submodule_via_product⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [star_pair_index]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 two_pow_le_ack_three)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) two_pow_le_ack_three))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
