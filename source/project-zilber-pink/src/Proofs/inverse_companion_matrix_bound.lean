module
public import Proofs.vojta_integral_functional
public import Proofs.basis_matrix_lift_properties
public import Proofs.entropy_degree_bounds
public import Proofs.local_factor_decomposition
public import Proofs.submodule_coloring_predicate
public import Proofs.coprime_matrix_submodule
public import Proofs.resultant_ring_map

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace inverse_companion_matrix_height

def inverse_power_matrix_entry (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def inverse_companion_matrix (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => inverse_power_matrix_entry Q i j

theorem inverse_matrix_times_companion_is_identity {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    inverse_companion_matrix Q e * matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [inverse_companion_matrix, matrix_step_filtration_foundations.bidiagonal_matrix]
  rw [Fin.sum_univ_eq_sum_range (fun j => inverse_power_matrix_entry Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold inverse_power_matrix_entry
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem inverse_matrix_entry_abs_bound {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((inverse_companion_matrix (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have h_one_le_gr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_one_le_gr
  simp only [inverse_companion_matrix, inverse_power_matrix_entry]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem card_bound_by_log (d e : ℕ) (hd : 1 ≤ d) :
    2 * entropy_bound_m ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold entropy_bound_m
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have h_last_bound_4 : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem height_drop_under_scalar_multiplication : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.sub_module_closure_inductive S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.normalized_degree (S.map (matrix_step_filtration_foundations.bidiagonal_matrix (1 : L) (-(Q : L)) e)) ≤
      h.normalized_degree S - finite_strict_complete_distance.theta_log_map S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have card_at_least_one : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast card_at_least_one
  have h_log_height_nonneg_2 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have q_pos_2 : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := matrix_step_filtration_foundations.bidiagonal_matrix (1 : L) (-(Q : L)) e with hm
  have h_m_ne_zero_2 : m = (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [matrix_step_filtration_foundations.linear_resultant_commutes_with_ring_map]; simp [hm]
  set h_aeval_in_o : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e with h_degree_bound_10
  have isderm_implies_homogeneity : m = toF h_aeval_in_o := by
    simp only [toF, h_degree_bound_10]; rw [matrix_step_filtration_foundations.linear_resultant_commutes_with_ring_map]; simp [hm]
  have witt_map_eq_2 : h_aeval_in_o = (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [matrix_step_filtration_foundations.linear_resultant_commutes_with_ring_map]; simp [h_degree_bound_10]
  obtain ⟨sZ, evaluation_property_2⟩ := euclidean_step_telescoping_bounds.coprime_matrix_left_inverse (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set galois_fixed_set := at_4 h.ω h_aeval_in_o with h_m_le_z_2
  have hsplit : at_4 h.ω (sZ.map (Int.castRingHom (𝓞 L))) * galois_fixed_set = 1 := by
    rw [h_m_le_z_2, ← map_multiplicative_on_matrix_product, witt_map_eq_2, ← Matrix.map_mul, evaluation_property_2, Matrix.map_one _ (map_zero _) (map_one _), map_preserves_identity_field_valuation_galois]
  set M := at_4 h.b m with hM
  have combined_geometry_hyp : M = matrix_map_int_to_ring ℚ galois_fixed_set := by rw [hM, isderm_implies_homogeneity]; exact field_matrix_toF_int_cast_map h.ω h.b h.b_eq h_aeval_in_o
  set T := at_4 h.b ((inverse_companion_matrix (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have alt_path_symplectic : T * M = 1 := by
    rw [hT, hM, ← map_multiplicative_on_matrix_product, h_m_ne_zero_2, ← Matrix.map_mul, inverse_matrix_times_companion_is_identity h_log_height_nonneg_2,
      Matrix.map_one _ (map_zero _) (map_one _), map_preserves_identity_field_valuation_galois]
  have nilpotent_approx_bound : matrix_bounded_by_entropy_decomposition_determinant T (1 / (Q : ℝ)) := by
    intro p q
    have complex_sign_to_zmod2 : T p q = inverse_companion_matrix (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (inverse_companion_matrix (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := inverse_matrix_entry_abs_bound hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [complex_sign_to_zmod2, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) q_pos_2.le
      _ = _ := mul_one _
  have hw1 := h.free_implies_ext_free S hS
  have exists_lift_with_decomposition : h.A.sub_module_closure_inductive ((h.e (Fin e) S).map M) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.matrix_product_height_identity hw1 T M
  rw [alt_path_symplectic, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, inf_bot_eq, h.deg.height_identity_matrix_zero hw1,
    h.deg.height_trivial_submodule_zero matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 M)] at hmul
  have boolean_component_weight : h.deg.entropy_adjusted_by_matrix (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have existence_of_differentiable_determinant_function : h.e (Fin e) S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 M (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 T ⊥) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono M bot_le
        _ = ⊥ := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, alt_path_symplectic, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
    rw [combined_geometry_hyp, h.deg.height_coe_integer_matrix hw1]
    unfold entropy_structure.atom_2
    simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff]
    rw [← combined_geometry_hyp, existence_of_differentiable_determinant_function, h.deg.algebraic_independence_from_number_field, integer_matrix_height_bounds.height_vanishes_for_right_inverse hsplit]
    ring
  have hle := h.deg.height_upper_bound_height_and_prime_bounds exists_lift_with_decomposition q_pos_2 nilpotent_approx_bound
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, alt_path_symplectic, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, h.log_cubed_map] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := card_bound_by_log (Fintype.card h.D) e card_at_least_one
  unfold Ext.normalized_degree
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.entropy_adjusted_by_matrix ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end inverse_companion_matrix_height
end additive_combinatorics_sieve.Field
