module
public import Proofs.entropy_step_convolution
public import Proofs.step_infimum_distance_metric
public import Proofs.step_function_subunit
public import Proofs.nonneg_coeff_p_adic_bound
import Proofs.filtration_step_pairings_2
import Proofs.lattice_truncation
import Proofs.resultant_ring_map
import Proofs.bidiagonal_valuation_decomp
import Proofs.submodule_lattice_operations
import Proofs.trunc_coeff_matrix

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.step_infimum_submodule_multiset

open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.matrix_step_filtration_foundations.cocycle_rotation_degree_bounds

section valuation_linear_combination_transcendence

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def single_element_data (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (v : Fin k) : matrix_step_filtration_foundations.matrix_step_function_data_structure M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  reduced_matrix_construction := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem single_element_step_infimum_decomposition (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (v : Fin k) (N : ℕ) :
    (single_element_data D v).step_infimum_submodule N = (reverse_window_sequence (D.z v) (D.R v)).preimage_2 (trunc_times_inverse (D.g v) (2 * D.R v) N) := by
  rw [matrix_step_function_data_structure.distance_function_infimum_formula]
  show (⨅ _ : Fin 1, (reverse_window_sequence (D.z v) (D.R v)).preimage_2 (trunc_times_inverse (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem le_single_element (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (v : Fin k) (N : ℕ) : D.step_infimum_submodule N ≤ (single_element_data D v).step_infimum_submodule N :=
  le_iInf fun _ => iInf_le _ v

theorem single_element_other (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {v w : Fin k} (h : w ≠ v) :
    (single_element_data D v).twisted_all_steps_in_complement (D.g w 0 1, -D.g w 0 0) := by
  have kernel_nonzero_2 : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.reduced_matrix_construction (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => kernel_nonzero_2 ?_, fun _ => kernel_nonzero_2⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem single_element_step_infimum_shift_invariance (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((single_element_data D v).step_infimum_submodule (n + Multiset.card r)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset D r) n (n + Multiset.card r)) =
      (single_element_data D v).step_infimum_submodule n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [additive_combinatorics_sieve.poly_from_multiset, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, trunc_one_diag_eq_one]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have coefficients_realizable_as_mvpolynomials : additive_combinatorics_sieve.poly_from_multiset D (w ::ₘ r) = matrix_row_to_poly (D.g w) 0 * additive_combinatorics_sieve.poly_from_multiset D r := by
      simp only [additive_combinatorics_sieve.poly_from_multiset, Multiset.map_cons, Multiset.prod_cons]
    have hmul : poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        bidiagonal_matrix (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset D r) n (n + Multiset.card r) := by
      rw [linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product _ (by have := additive_combinatorics_sieve.poly_degree_bound_additive_combinatorics_sieve D r; omega), coefficients_realizable_as_mvpolynomials]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      (single_element_data D v).distance_increment_step_pair (single_element_other D hw), ih']

theorem monotone_multiset (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N ≤ additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (additive_combinatorics_sieve.submodule_cons_monotone D (by rw [Multiset.card_add]; omega) w)

theorem submodule_from_multiset_split (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e (a + b) n =
      (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e a (n + Multiset.card b)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset D b) n (n + Multiset.card b)) := by
  have hP : additive_combinatorics_sieve.poly_from_multiset D (a + b) = additive_combinatorics_sieve.poly_from_multiset D a * additive_combinatorics_sieve.poly_from_multiset D b := by
    simp only [additive_combinatorics_sieve.poly_from_multiset, Multiset.map_add, Multiset.prod_add]
  rw [additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve, additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    trunc_mul_trunc_eq_trunc_product _ (by have := additive_combinatorics_sieve.poly_degree_bound_additive_combinatorics_sieve D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem full_multiset_eq (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {e : ℕ} (he : e ≤ 2 * D.total_rank_sum + 1) (N : ℕ) :
    additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e (additive_combinatorics_sieve.doubled_univ_multiset D) N = D.full_convolution_bound e N := by
  have hcard : Multiset.card (additive_combinatorics_sieve.doubled_univ_multiset D) = 2 * D.total_rank_sum := by
    rw [additive_combinatorics_sieve.doubled_univ_multiset, Multiset.card_bind, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have H_product_rule : additive_combinatorics_sieve.poly_from_multiset D (additive_combinatorics_sieve.doubled_univ_multiset D) = D.product_degree_multiplicative := by
    simp [additive_combinatorics_sieve.poly_from_multiset, additive_combinatorics_sieve.doubled_univ_multiset, Multiset.map_bind, Multiset.prod_bind, matrix_step_filtration_foundations.matrix_step_function_data_structure.product_degree_multiplicative,
      Finset.prod_eq_multiset_prod]
  simp only [additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve, H_product_rule, matrix_step_filtration_foundations.matrix_step_function_data_structure.full_convolution_bound, min_eq_left he]
  rw [hcard]

theorem poly_from_multiset_nonzero (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (r : Multiset (Fin k)) : additive_combinatorics_sieve.poly_from_multiset D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply filtration_step_bounds_pairings.g_pair_nonzero D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [matrix_row_to_poly] at h1 h2
  simp [h1, h2]

theorem map_invariant_step_infimum_submodule_multiset (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    finite_strict_complete_distance.is_pow_of_succ (A.map (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset D r) n (n + Multiset.card r))) = finite_strict_complete_distance.is_pow_of_succ A := by
  rw [finite_strict_complete_distance.rank_map_decomposition (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset D r) n (n + Multiset.card r)) A,
    companion_matrix_kernel_trivial (poly_from_multiset_nonzero D r) n _ (additive_combinatorics_sieve.poly_degree_bound_additive_combinatorics_sieve D r), inf_bot_eq, finite_strict_complete_distance.rank_bot_zero,
    add_zero]

variable [Infinite K]

theorem smith_form_gauss_word_identity (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {e : ℕ} (he : e ≤ 2 * D.total_rank_sum) {m : Multiset (Fin k)}
    (hm : m ≤ additive_combinatorics_sieve.doubled_univ_multiset D) {p : K × K} (hp : D.twisted_all_steps_in_complement p) {N : ℕ} (hN : e ≤ N) :
    (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N).map (row_vector_from_pair p N) = (D.step_infimum_submodule e).map (row_vector_from_pair p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N ≤ D.full_convolution_bound e N := by
      have := monotone_multiset D (e := e) (N := N) (m := m) (by omega) (additive_combinatorics_sieve.doubled_univ_multiset D - m)
      rwa [add_tsub_cancel_of_le hm, full_multiset_eq D (by omega)] at this
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h1).trans ?_
    rw [← D.eq_map_step_submodule_rank_defects e hp]
    exact le_iSup (fun e' => ((D.make_bound_element e).b e').map (row_vector_from_pair p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := monotone_multiset D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, additive_combinatorics_sieve.submodule_empty_multiset] at h0
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (isUnit_iff_ne_zero.2 hαβ), ← linear_product_factorization_valuations.companion_annihilates, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (additive_combinatorics_sieve.submodule_map_shift_bound D (by omega) α β)

theorem log_cubed_bound_submodule_increment (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {e : ℕ} (he : e ≤ 2 * D.total_rank_sum) {m : Multiset (Fin k)}
    (hm : m ≤ additive_combinatorics_sieve.doubled_univ_multiset D) {N : ℕ} (hN : e ≤ N) :
    finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m (N + 1)) = finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N) + D.density_x e := by
  obtain ⟨p, hp⟩ := filtration_step_bounds_pairings.exists_nonvanishing_pair D
  have hq : D.twisted_all_steps_in_complement (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def] at h ⊢
      linear_combination -h
  have hC : (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m (N + 1)).preimage_2 (bidiagonal_matrix p.2 (-p.1) N) = additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N :=
    additive_combinatorics_sieve.submodule_map_truncation D (α := p.2) (β := -p.1) hq (by omega)
  have kernel_nonzero_2 : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have existence_of_differentiable_determinant_function : additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m (N + 1) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (row_vector_from_pair p (N + 1)) ⊥ =
      (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N).map (bidiagonal_matrix p.2 (-p.1) N) := by
    rw [submodule_orthogonal_complement_eq_map hp.1 N, inf_comm, ← matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, hC]
  have hinj : finite_strict_complete_distance.is_pow_of_succ ((additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N).map (bidiagonal_matrix p.2 (-p.1) N)) = finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N) := by
    rw [finite_strict_complete_distance.rank_map_decomposition (bidiagonal_matrix p.2 (-p.1) N) (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N), linear_product_factorization_valuations.kernel_trivial kernel_nonzero_2 N,
      inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero]
  rw [finite_strict_complete_distance.rank_map_decomposition (row_vector_from_pair p (N + 1)) (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m (N + 1)), existence_of_differentiable_determinant_function, hinj,
    smith_form_gauss_word_identity D he hm hp (by omega), D.eval_odd_identity_via_good_point hp e]
  ring

theorem log_cubed_bound_submodule_linear (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {e : ℕ} (he : e ≤ 2 * D.total_rank_sum) {m : Multiset (Fin k)}
    (hm : m ≤ additive_combinatorics_sieve.doubled_univ_multiset D) {N : ℕ} (hN : e ≤ N) :
    finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m N) = finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve D e m e) + (N - e : ℕ) * D.density_x e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [log_cubed_bound_submodule_increment D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end valuation_linear_combination_transcendence

open entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

theorem matroid_local_energy_density_bound {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.total_rank_sum) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ additive_combinatorics_sieve.doubled_univ_multiset E.tomatrix_step_function_data_structure) :
    (E.R v : ℝ) * (E.make_bound_element e).rank_in_subset - (E.make_bound_element e).local_energy_density (E.g v) (E.z v) (E.R v) ≤
      finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e (m + Multiset.replicate (2 * E.R v) v) e) -
        finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set shift_erase := additive_combinatorics_sieve.doubled_univ_multiset E.tomatrix_step_function_data_structure - m' with h_prod_bound
  have hsum : m' + shift_erase = additive_combinatorics_sieve.doubled_univ_multiset E.tomatrix_step_function_data_structure := add_tsub_cancel_of_le hm
  have hmn : m ≤ additive_combinatorics_sieve.doubled_univ_multiset E.tomatrix_step_function_data_structure := le_trans (Multiset.le_add_right m _) hm
  have fiber_count_indexed : Multiset.count v (additive_combinatorics_sieve.doubled_univ_multiset E.tomatrix_step_function_data_structure) = 2 * E.R v := by
    rw [additive_combinatorics_sieve.doubled_univ_multiset, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have h_analytic_minor : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have coord_i_le_k_sq : ∀ w ∈ shift_erase, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [h_prod_bound, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' N) - finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m N) =
      finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' e) - finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m e) := by
    intro N hN
    rw [log_cubed_bound_submodule_linear E.tomatrix_step_function_data_structure he hm hN, log_cubed_bound_submodule_linear E.tomatrix_step_function_data_structure he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card shift_erase →
      finite_strict_complete_distance.is_pow_of_succ ((E.make_bound_element e).b n) - finite_strict_complete_distance.is_pow_of_succ ((E.make_bound_element e).b n ⊓
          (reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) n)) ≤
        finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' e) - finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m e) := by
    intro n hn
    change finite_strict_complete_distance.is_pow_of_succ (E.full_convolution_bound e n) - finite_strict_complete_distance.is_pow_of_succ (E.full_convolution_bound e n ⊓
      (reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) n)) ≤ _
    have hF : additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m (n + Multiset.card shift_erase) ≤
        (reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) (n + Multiset.card shift_erase)) := by
      calc additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m (n + Multiset.card shift_erase)
          ≤ ((single_element_data E.tomatrix_step_function_data_structure v).step_infimum_submodule (n + Multiset.card shift_erase + Multiset.card m)).preimage_2
              (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset E.tomatrix_step_function_data_structure m) (n + Multiset.card shift_erase)
                (n + Multiset.card shift_erase + Multiset.card m)) :=
            matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ((E.submodule_le_module_at_larger_level (by omega)).trans (le_single_element E.tomatrix_step_function_data_structure v _))
        _ = _ := by rw [single_element_step_infimum_shift_invariance E.tomatrix_step_function_data_structure v m hvm, single_element_step_infimum_decomposition]
    have h_le_hi : additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m (n + Multiset.card shift_erase) ≤
        additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' (n + Multiset.card shift_erase) := monotone_multiset E.tomatrix_step_function_data_structure (by omega) _
    have hH : E.full_convolution_bound e n = (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' (n + Multiset.card shift_erase)).preimage_2
        (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset E.tomatrix_step_function_data_structure shift_erase) n (n + Multiset.card shift_erase)) := by
      rw [← full_multiset_eq E.tomatrix_step_function_data_structure (by omega) n, ← hsum, submodule_from_multiset_split]
    have hY : (E.full_convolution_bound e n).map (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset E.tomatrix_step_function_data_structure shift_erase) n (n + Multiset.card shift_erase)) ≤
        additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' (n + Multiset.card shift_erase) := by
      rw [hH]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _
    have h_second_3 : (E.full_convolution_bound e n).map (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset E.tomatrix_step_function_data_structure shift_erase) n (n + Multiset.card shift_erase)) ⊓
          (reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) (n + Multiset.card shift_erase)) =
        (E.full_convolution_bound e n ⊓ (reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) n)).map
          (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset E.tomatrix_step_function_data_structure shift_erase) n (n + Multiset.card shift_erase)) := by
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, ← single_element_step_infimum_decomposition, ← single_element_step_infimum_decomposition, single_element_step_infimum_shift_invariance E.tomatrix_step_function_data_structure v shift_erase coord_i_le_k_sq n]
    have h_cell_lift := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' (n + Multiset.card shift_erase))
      ((reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) (n + Multiset.card shift_erase)))
    have modular_law := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation
      ((E.full_convolution_bound e n).map (poly_coeff_matrix_matrix_step_filtration_foundations (additive_combinatorics_sieve.poly_from_multiset E.tomatrix_step_function_data_structure shift_erase) n (n + Multiset.card shift_erase)))
      ((reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) (n + Multiset.card shift_erase)))
    have hsup := finite_strict_complete_distance.val_strictMono_x.monotone (sup_le_sup_right hY
      ((reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) (n + Multiset.card shift_erase))))
    have hinf := finite_strict_complete_distance.val_strictMono_x.monotone (le_inf h_le_hi hF)
    rw [h_second_3, map_invariant_step_infimum_submodule_multiset, map_invariant_step_infimum_submodule_multiset] at modular_law
    have hc := hconst (n + Multiset.card shift_erase) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.make_bound_element e).tendsto_meet_intersection (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => reverse_window_sequence (E.z v) (E.R v))
  have iterated_tower_bounds := (E.make_bound_element e).tendsto_meet_intersection (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 iterated_tower_bounds
  simp only [Fin.sum_univ_one, iInf_const, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, inf_top_eq] at T1 iterated_tower_bounds
  have hlim := le_of_tendsto (iterated_tower_bounds.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show finite_strict_complete_distance.is_pow_of_succ ((E.make_bound_element e).b (n + 2 * E.R v)) - finite_strict_complete_distance.is_pow_of_succ ((E.make_bound_element e).b n) -
      (finite_strict_complete_distance.is_pow_of_succ ((E.make_bound_element e).b (n + 2 * E.R v) ⊓
        (reverse_window_sequence (E.z v) (E.R v)).preimage_2 (trunc_times_inverse (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          finite_strict_complete_distance.is_pow_of_succ ((E.make_bound_element e).b n)) ≤
        finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m' e) - finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m e)
    linarith⟩)
  have left_kernel_of_one_minus_eps := (E.make_bound_element e).degree_of_group_action hg (2 * E.R v)
  unfold integral_element_structure.local_energy_density
  push_cast at left_kernel_of_one_minus_eps
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.step_infimum_submodule_multiset

