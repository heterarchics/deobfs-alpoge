import Proofs.analytic_deformation

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.galois_descent_framework
open Matrix Filter Topology matrix_quadratic_form_bounds.noetherian_fiberwise_analysis MvPolynomial

variable {g r K : ℕ}

def psi_alpha (M : ℕ) (ceil_t_pow : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - ceil_t_pow i / M) fun j => (m j : ℂ)

def theta_function_decomposition_theta_function_analytic_deformation (M : ℕ) (φ : neighborhood_structure (g + r) → ℂ) : Prop :=
  ∃ (ceil_t_pow : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((psi_alpha M ceil_t_pow m n ⬝ᵥ T *ᵥ psi_alpha M ceil_t_pow m n) / 2))

theorem analytic_continuation_of_theta (ha : covering_map_height_bound) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (ceil_t_pow : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (co_intertwining : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (root_of_unity_map ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((psi_alpha M ceil_t_pow m n ⬝ᵥ delta_i w ζ *ᵥ psi_alpha M ceil_t_pow m n) / 2))) ∧
      ∀ q ∈ closure (root_of_unity_map '' {ζ | main_arithmetic_geometry_results c (delta_i w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := quadratic_form_bound_span.exists_valuation ha M hM w hw (Fin.addCases ceil_t_pow fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [co_intertwining _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases ceil_t_pow fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = psi_alpha M ceil_t_pow m n := by
      funext a
      induction a using Fin.addCases <;> simp [psi_alpha]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def fintype_index (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def reindexed_product_function (b : Bool) : ℤ := cond b 1 (-1)
def saturation_set (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : neighborhood_structure r :=
  Matrix.of fun a b => (reindexed_product_function (s (a, b)) : ℂ) * ζ (fintype_index K (a, b))
def F_S_inverse (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def alternating_form_structure (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : neighborhood_structure (g + r) :=
  delta_i w (F_S_inverse ζ) + small_nats_distinct_mod_p_private g (saturation_set s ζ + (saturation_set s ζ)ᵀ)
def mask_deterministic (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, delta_i w (F_S_inverse ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaled_matrix k (delta_i w (F_S_inverse ζ)) else 0) ∧
    (saturation_set s ζ).IsSymm

theorem sign_squared_is_one (b : Bool) : (reindexed_product_function b : ℂ) * reindexed_product_function b = 1 := by cases b <;> simp [reindexed_product_function]

theorem weight_matrix_entry_polynomial (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    is_integer_linear_form fun ζ : Fin (K + r * r) → ℂ => delta_i w (F_S_inverse ζ) a b := by
  have := finset_sum_theta_function_analytic_deformation Finset.univ _ fun j => (coord_projection (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [delta_i, F_S_inverse, mul_comm] using this

theorem sign_matrix_entry_polynomial (s : Fin r × Fin r → Bool) (a b : Fin r) : is_integer_linear_form fun ζ : Fin (K + r * r) → ℂ => saturation_set s ζ a b :=
  (coord_projection _).mul _

theorem analytic_functions_yield_counting_bound (h0 : main_subspace_theorem_statement) (ha : covering_map_height_bound) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : neighborhood_structure (g + r) → α → ℂ) (hθ : ∀ k, theta_function_decomposition_theta_function_analytic_deformation M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (delta_i w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    nat_le_mul_bound δ ι L κ β θ ε (alternating_form_structure w s '' {ζ | mask_deterministic k w s ζ ∧ main_arithmetic_geometry_results c (delta_i w (F_S_inverse ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), is_integer_linear_form fun ζ => eval_grid_pair (alternating_form_structure w s ζ) p := by
    rintro ⟨a, b⟩
    refine (weight_matrix_entry_polynomial w a b).add (ψ := fun ζ => small_nats_distinct_mod_p_private g (saturation_set s ζ + (saturation_set s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [block_embed_top_row_zero] using zero_theta_function_analytic_deformation
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [block_embed_right_col_zero] using zero_theta_function_analytic_deformation
      | right j =>
        simp only [block_embed_bottom_right_eq]
        exact (sign_matrix_entry_polynomial s i j).add (sign_matrix_entry_polynomial s j i)
  choose compatible_homomorphism_data hB using l1
  choose C1 spectrum_map_comp_3 using fun p : Fin r × Fin r => (weight_matrix_entry_polynomial w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).sub_2
    ((finset_sum_theta_function_analytic_deformation Finset.univ _ fun a : Fin g => weight_matrix_entry_polynomial w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose main_rank_bound implication_chain_4 using fun p : Fin r × Fin r => (sign_matrix_entry_polynomial (K := K) s p.2 p.1).sub_2 (sign_matrix_entry_polynomial s p.1 p.2)
  have con : ∀ ζ, linear_combination_of_evaluations (Sum.elim C1 main_rank_bound) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ mask_deterministic k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, mask_deterministic, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [linear_combination_of_evaluations, Sum.elim_inl, ← spectrum_map_comp_3, scaled_matrix]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [linear_combination_of_evaluations, Sum.elim_inr, ← implication_chain_4, Pi.zero_apply, sub_eq_zero]
  have witt_trunc_lift : ∀ ζ, (alternating_form_structure w s ζ).IsSymm := fun ζ => by
    refine (weighted_sum_matrix_is_symmetric _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [block_embed_top_row_zero, block_embed_right_col_zero]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [block_embed_top_row_zero, block_embed_right_col_zero]
      | right j => simp [block_embed_bottom_right_eq, add_comm]
  refine symmetric_matrix_counting_from_injection h0 δ L κ β θ hε (alternating_form_structure w s) compatible_homomorphism_data (Sum.elim C1 main_rank_bound) _ (fun ζ => funext fun p => hB p ζ) witt_trunc_lift
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (fintype_index K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (fintype_index K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := (con ζ').1 b
    have e1 : ∀ a b, delta_i w (F_S_inverse ζ) (Fin.castAdd r a) b = delta_i w (F_S_inverse ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [alternating_form_structure, block_embed_top_row_zero] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : delta_i w (F_S_inverse ζ) = delta_i w (F_S_inverse ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [alternating_form_structure, block_embed_right_col_zero] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, bound_iterated, scaled_matrix, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have g_inverse_lipschitz := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [alternating_form_structure, e2, a2.eq, k_leq_R_bound.eq, Matrix.add_apply, block_embed_bottom_right_eq] at g_inverse_lipschitz
      simp only [saturation_set, Matrix.of_apply] at g_inverse_lipschitz
      show ζ (fintype_index K (i, j)) = ζ' (fintype_index K (i, j))
      linear_combination (reindexed_product_function (s (i, j)) : ℂ) / 2 * g_inverse_lipschitz - (ζ (fintype_index K (i, j)) - ζ' (fintype_index K (i, j))) * sign_squared_is_one (s (i, j))
  · obtain ⟨ceil_t_pow, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := analytic_continuation_of_theta ha M hM w hw ceil_t_pow m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * reindexed_product_function (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [reindexed_product_function]⟩
        · exact ⟨2, by simp [reindexed_product_function]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (F_S_inverse : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (F_S_inverse x) * ∏ p, x (fintype_index K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (fintype_index K p)).analyticAt q).fun_pow _)⟩
    · show F (root_of_unity_map (F_S_inverse ζ)) * _ = _
      rw [f1, show θ (alternating_form_structure w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [root_of_unity_map, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, alternating_form_structure,
        add_mulVec, dotProduct_add, block_embed_quadratic_form]
      congr 2
      have e : ∑ i, ∑ j, psi_alpha M ceil_t_pow m a (Fin.natAdd g i) * (saturation_set s ζ + (saturation_set s ζ)ᵀ) i j * psi_alpha M ceil_t_pow m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * reindexed_product_function (s p) * ζ (fintype_index K p) := by
        simp only [psi_alpha, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, saturation_set, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨F_S_inverse ζ, h.2.1, rfl⟩

theorem counting_bound_simplified (h0 : main_subspace_theorem_statement) (hch : weight_distribution_existence) (ha : covering_map_height_bound) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : neighborhood_structure (g + r) → α → ℂ)
    (hθ : ∀ k, theta_function_decomposition_theta_function_analytic_deformation M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    nat_le_mul_bound δ ι L κ β θ ε {T | matrix_structured_properties c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have zero_pos_def : 0 < D := by linarith
  refine symmetric_matrix_counting_union _ (fun x : Fin n × (Fin r × Fin r → Bool) => analytic_functions_yield_counting_bound h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : matrix_structured_properties c B T := hT
  let Ω : neighborhood_structure r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then scaled_matrix k T else 0) / 2
  have interior_set : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.witt_trunc_lift.apply, eq_comm]
  let T' := T - small_nats_distinct_mod_p_private g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', block_embed_top_row_zero]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', block_embed_right_col_zero]
  have sum_bounded_by_next_growth : scaled_matrix k T' = scaled_matrix k T := by simp only [scaled_matrix, t1]
  have opaque_implication_3 : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaled_matrix k T' else 0 := fun i j => by
    rw [sum_bounded_by_next_growth]
    simp only [T', interior_set.eq, Matrix.sub_apply, block_embed_bottom_right_eq, Matrix.add_apply]
    simp [Ω]
  have implies_four_properties : tail_2 T' = tail_2 T := by simp only [tail_2, t1]
  have implies_conjunction_of_properties : ∀ i j : Fin r, |(if i = j then scaled_matrix k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (scaled_matrix k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [scaled_matrix]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have entropy_bound_m : matrix_structured_properties c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, implies_four_properties ▸ hT.lo, implies_four_properties ▸ hT.off, implies_four_properties ▸ hT.q, by
      simpa only [implies_four_properties, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.witt_trunc_lift.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.witt_trunc_lift.apply]
        | right j => simp only [opaque_implication_3, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [opaque_implication_3, sum_bounded_by_next_growth]; linarith [implies_conjunction_of_properties i j]
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := existence_positive_vector hc k hk T' entropy_bound_m opaque_implication_3
  have i0 := inv_pos.2 zero_pos_def
  obtain ⟨i, ζ, integer_matrix_one, total_scale⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (entropy_bound_m.witt_trunc_lift.smul _)
    (fun a => mul_pos i0 (c2.trans_le (one_le_y_x a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ zero_pos_def, mul_one]
      exact entropy_bound_m.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (h_zero_set_cover m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    reindexed_product_function (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : delta_i (w i) (F_S_inverse ξ) = T' := by
    ext a b
    have := congrFun (congrFun integer_matrix_one a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
    simp only [delta_i, F_S_inverse, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have c0_prime_bound : saturation_set s ξ = Ω := by
    ext a b
    simp only [saturation_set, ξ, fintype_index, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, sign_squared_is_one, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ opaque_implication_3, c0_prime_bound ▸ interior_set⟩, fun m => ?_, fun j => ?_⟩, by simp only [alternating_form_structure, x1, c0_prime_bound, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((h_zero_set_cover m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (one_le_y_x a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos zero_pos_def]
      exact ⟨mul_nonneg zero_pos_def.le (total_scale j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (total_scale j).2 zero_pos_def.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have bound_iterated := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have k_leq_R_bound := abs_le.1 (implies_conjunction_of_properties p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [bound_iterated.1, bound_iterated.2, k_leq_R_bound.1, k_leq_R_bound.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : reindexed_product_function (s p) = 1 := by simp [s, reindexed_product_function, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : reindexed_product_function (s p) = -1 := by simp [s, reindexed_product_function, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end theta_series_lie_algebra.galois_descent_framework
