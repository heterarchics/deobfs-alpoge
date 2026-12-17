import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V polynomial_variable_generators

namespace product_exponent_decomposition

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_exponent_eq_pow {α : Type} [CommMonoid α] (F : simplified_variable_index_type s r φ → α) (a : simplified_variable_index_type s r φ)
    (n : ℕ) : ∏ x, F x ^ mk_val_x a n x = F a ^ n := by
  simp [mk_val_x, pow_ite]

theorem product_decomposition_with_partition {α : Type} [CommMonoid α] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : simplified_variable_index_type s r φ → α) :
    ∏ x, F x ^ valuation_sum_one P j f x = F (bool_to_index (P.shape f).real) * ∏ i, F (tag_inr_inr_inr_inr_inl j f i) := by
  simp only [valuation_sum_one, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_exponent_eq_pow]
  rw [Finset.prod_comm]
  simp only [prod_exponent_eq_pow, pow_one]

omit [Fintype φ] in
theorem exponent_bounded (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ) (x : simplified_variable_index_type s r φ) :
    valuation_sum_one P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : simplified_variable_index_type s r φ, mk_val_x a 1 x ≤ 1 := fun a => by
    unfold mk_val_x; split_ifs <;> simp
  simp only [valuation_sum_one, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end product_exponent_decomposition

open product_exponent_decomposition in
theorem construction_recurrence_relations_hold : product_exponent_decomposition := by
  intro h_intro_45 h_extra_hypothesis_5 s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * ring_hom_from_pq c x (choose_rep P 𝓛 g 0 (kind_one_indicator P j f i)) = 0
    simp [choose_rep, kind_one_indicator, hk']
  · show ring_hom_from_pq c x (pair_generator j f q) = 0
    simp [pair_generator, not_le.mpr hq]
  set F : simplified_variable_index_type s r φ → R := fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)
  have hE : E * ∏ i, F i ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [← hden, mul_comm]
    simp [mk_n_pair, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_set_eq_singleton; omega
  have hk : ∀ i, valuation_sum_one P j f i ≤ fin_to_finsupp_degree_vector g := fun i =>
    (exponent_bounded P j f i).trans (by unfold fin_to_finsupp_degree_vector; nlinarith)
  have hfr : ∀ (k : simplified_variable_index_type s r φ → ℕ) a,
      ring_hom_from_pq c x (choose_rep P 𝓛 g k a) = ring_hom_from_pq c x a * ∏ i, F i ^ (fin_to_finsupp_degree_vector g - k i) := by
    intro k a
    simp only [choose_rep, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (square_matrix_from 𝓛 j f).map (ring_hom_from_pq c x)
  set M := (matrix_entry_sigma_v P 𝓛 j f).map (ring_hom_from_pq c x)
  have det_bound_divisibility : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show ring_hom_from_pq c x (pair_generator j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [pair_generator, hki']
  have den_le_n : ∏ i, F i ^ valuation_sum_one P j f i = ring_hom_from_pq c x (bool_generator (P.shape f).real) * B.det := by
    rw [product_decomposition_with_partition, det_bound_divisibility]; rfl
  set w := E * ∏ i, F i ^ (fin_to_finsupp_degree_vector g - valuation_sum_one P j f i) with hw
  have hwu : w * (ring_hom_from_pq c x (bool_generator (P.shape f).real) * B.det) = 1 := by
    have := h_intro_45 R (simplified_variable_index_type s r φ) F (fin_to_finsupp_degree_vector g) (valuation_sum_one P j f) E 1 hk hE
    rwa [one_mul, den_le_n] at this
  have h_in_z_a : (matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate).map (ring_hom_from_pq c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (ring_hom_from_pq c x) _
  have hcol : ∀ i, ring_hom_from_pq c x (cofactor_like_expression P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * ring_hom_from_pq c x (kind_one_indicator P j f i) * B.det := by
    intro i
    rw [cofactor_like_expression, map_sub, map_mul, map_mul, map_intCast, map_prod, det_bound_divisibility, ← h_in_z_a]
    rfl
  have hY : ∀ i, E * ring_hom_from_pq c x (choose_rep P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i)) =
      w * ring_hom_from_pq c x (cofactor_like_expression P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have delta_bound_hypothesis : ∀ i, E * ring_hom_from_pq c x (choose_rep P 𝓛 g 0 (kind_one_indicator P j f i)) =
      ring_hom_from_pq c x (kind_one_indicator P j f i) := by
    intro i
    have := h_intro_45 R (simplified_variable_index_type s r φ) F (fin_to_finsupp_degree_vector g) 0 E (ring_hom_from_pq c x (kind_one_indicator P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_eval_eq_15 : M l k = ring_hom_from_pq c x (bool_generator (P.shape f).real) * ring_hom_from_pq c x (size (P.shape f).real) ^
      P.σ j k * P.extend_derivations_to_adjoin (build_evaluation_structure P 𝓛 D W T e t g c x E) j l k := by
    show ring_hom_from_pq c x (matrix_entry_sigma_v P 𝓛 j f l k) = _
    simp only [matrix_entry_sigma_v, map_mul, map_pow]
    rw [(h_extra_hypothesis_5 s r φ 𝓛.γ R P c x (build_evaluation_structure P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show ring_hom_from_pq c x (bool_generator (P.shape f).real) * ring_hom_from_pq c x (size (P.shape f).real) ^ P.σ j k *
      P.extend_derivations_to_adjoin (build_evaluation_structure P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (ring_hom_from_pq c x (bool_generator (P.shape f).real) *
      (E * ring_hom_from_pq c x (choose_rep P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * ring_hom_from_pq c x (choose_rep P 𝓛 g 0 (kind_one_indicator P j f i)))) * B i k
  simp only [hY, delta_bound_hypothesis, hcol, ← h_eval_eq_15]
  have key : ∀ i, (ring_hom_from_pq c x (bool_generator (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * ring_hom_from_pq c x (kind_one_indicator P j f i) * B.det)) +
      ((P.shape f).e l : R) * ring_hom_from_pq c x (kind_one_indicator P j f i)) * B i k =
      ring_hom_from_pq c x (bool_generator (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * ring_hom_from_pq c x (kind_one_indicator P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end bounded_height_framework_2.witt_vector_valuation_filtration
