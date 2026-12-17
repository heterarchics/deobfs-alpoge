import Proofs.adic_valuation_approximation
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
open Matrix NumberField
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n m : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac m}
end
theorem sc_class_conclusion_from_hypotheses [fast_growing_bounds_algebraic.T.Sc] (auxiliary_result_B : uniform_bounded_prime_existence) (M_of : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_2_commutator_property) (diag_weight_shift : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.trace_valuation_bound_weight_decomposition_proximity_3 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := M_of c₁
  obtain ⟨C₃, h₃⟩ := diag_weight_shift c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta chain_tails_property j hj l hl σ => ?_⟩
  obtain ⟨-, eK, eisenstein_e2, -, -, -, span_of_algebra_map_image⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (chain_tails_property.2.2 l).2 hl
  rw [eisenstein_e2] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' span_of_algebra_map_image
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, h_b_pi_pos⟩ := h₃ _ _ _ (p_adic_val l) _ d.ok.1 d.h' d.ty.2 (d.extract_witness_from_existential_bounded_field_degree_framework.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK eisenstein_e2
  have eg : ∀ (a a' : algebraic_group_decomposition κ.D₁.n) x x', x * (x⁻¹ * shifted_finsupp_construction l a * (x'⁻¹ * shifted_finsupp_construction l a')⁻¹) * x'⁻¹ = shifted_finsupp_construction l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.quarter_min.2.1
  have evaluation_norm_bound : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [valuation_of_natural_at_least_one_over_n, p_adic_norm_formula l q0, inv_inv]
  have bound_iterated : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (height_one_inv_le_two l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (height_one_inv_le_two l)
  have nm := fun y hy s => p_adic_valuation_approximation (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) h_b_pi_pos S₄ (by positivity) hy
  have matrix_int_cast := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : is_integer_matrix_shimura_heights_and_zariski_topology q A) (e : q ∣ q₁) => evaluation_norm_bound ▸ valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal a e q0
  have h_wronskian_pair := fun j => matrix_int_cast (s.scaling_factor_existence.2.1.pr j).2.1 κ.num.1
  have j_invariant_shifted_product := matrix_int_cast κ.b.rat.2.2.1 dvd_rfl
  have valuation_bound_11 := matrix_int_cast κ.b.rat.2.2.2.1 dvd_rfl
  have index_three := valuation_rank_identity_minus_sum bound_iterated h_wronskian_pair
  rw [← map_finset_sum_matrix, ← one_matrix_degree_bound σ, ← map_preserves_matrix_subtraction, complement_of_sum_fixed_by_sigma σ s.scaling_factor_existence.2.1] at index_three
  have G₁ := valuation_rank_map_preservation (τ.v l) S₁
  have G₂ := valuation_rank_map_preservation (τ.v l) S₂
  have W : ∀ g : algebraic_group_decomposition κ.D₁.n, shifted_finsupp_construction l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → lifting_condition_integrality_embedding_bounded (p_adic_val l) r ((shifted_finsupp_construction l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → lifting_condition_integrality_embedding_bounded (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * map_ofReal_formula g.1) :=
    fun g m r height_zero_real b e => by
      have := valuation_bound_11.mul (valuation_rank_map_preservation (τ.v l) b) (by positivity) height_zero_real
      rwa [mul_sub, mul_one, ← show d.e₁ * (shifted_finsupp_construction l g).1 = (shifted_finsupp_construction l g).1 * d.e₁ from m.2.1 _ d.cut.1, map_preserves_matrix_subtraction, bounded_mat_mul, decomposition_kappa_map, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (shifted_finsupp_construction l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [decomposition_kappa_map, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, map_trace_matrix, bounded_mat_mul, reduction_idempotent, complement_of_sum_fixed_by_sigma σ s.scaling_factor_existence.2.1, inv_eq_iff_eq_inv.1 evaluation_norm_bound, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ bound_iterated
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have double_submodule_via_product := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have triple_product_of_t_minus_one_is_zero : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace bound_iterated := bound_iterated.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace h_wronskian_pair := matrix_valuation_monotone_in_rank (h_wronskian_pair j) u1
  replace j_invariant_shifted_product := matrix_valuation_monotone_in_rank j_invariant_shifted_product u1
  replace valuation_bound_11 := matrix_valuation_monotone_in_rank valuation_bound_11 u1
  replace index_three := matrix_valuation_monotone_in_rank index_three u1
  have e_base_sequence : 0 < B := one_pos.trans_le bound_iterated
  have fin : ∀ {x y t : ℝ} {X : sq_matrix D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : sq_matrix κ.D₁.n ℂ}, lifting_condition_integrality_embedding_bounded (τ.v l).toVal x X →
      lifting_condition_integrality_embedding_bounded (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : sq_matrix κ.D₁.n ℂ)]
    exact (main_convergence_result_torus_fourier_theta_series ((a.mul b p q).mul j_invariant_shifted_product (by positivity) e_base_sequence.le) (by positivity)).trans w
  refine ⟨fin ((((h_wronskian_pair.mul valuation_bound_11 e_base_sequence.le e_base_sequence.le).mul (matrix_valuation_monotone_in_rank G₁ triple_product_of_t_minus_one_is_zero) (by positivity) (by positivity)).mul j_invariant_shifted_product (by positivity) e_base_sequence.le).mul index_three
    (by positivity) e_base_sequence.le) (valuation_bound_11.mul (matrix_valuation_monotone_in_rank G₂ triple_product_of_t_minus_one_is_zero) e_base_sequence.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := span_of_algebra_map_image.off σ nb
  replace W₁ := matrix_valuation_monotone_in_rank (W₁ o₁) double_submodule_via_product
  replace W₂ := matrix_valuation_monotone_in_rank (W₂ o₁) double_submodule_via_product
  have X := h_wronskian_pair.mul W₁ e_base_sequence.le e_base_sequence.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul j_invariant_shifted_product (by positivity) e_base_sequence.le).mul index_three (by positivity) e_base_sequence.le) W₂ (by positivity) e_base_sequence.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ bound_iterated (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun component_x => ?_⟩
  have height_zero_real := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => component_x z (le_sup_left (a := s.L) m)
  rw [map_sigma_eq_id_under_condition σ (s.scaling_factor_existence.2.1.pr j).2.2.1 fun z m => component_x z (le_sup_right (a := s.L) m)] at h_wronskian_pair ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) e_base_sequence.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bound_iterated (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.top_level_sigma_equals_base.w.1
  have := small bound_iterated height_zero_real (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.left_intertwining _) (o₂ ▸ jp.right_intertwining _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, mem_filter_decreasing e.2 (by gcongr)⟩) j_invariant_shifted_product valuation_bound_11 W₁ h_wronskian_pair
    (fun y => projection_annihilates_orthogonal s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (wt_subset_lo le_rfl (mem_wt_iff_eigenvalue.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.span_covers_top _ hw).1 _ (by have := complement_projection_maps_into_T s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => index_three p k) p
  exact this
end almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
