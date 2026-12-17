module

public import Proofs.fiber_count_approximation

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def pushforward_sum (w : Y → nnreal_weighted_index) (r : Y → X) (x : X) : nnreal_weighted_index := ∑ y, is_unit_of_is_unit_submodule (x = r y) * w y

lemma pushforward_sum_preserves_interval {w : Y → nnreal_weighted_index} (h : ∀ y, support_in_range lo hi (w y)) (r : Y → X) (x : X) : support_in_range lo hi (pushforward_sum w r x) :=
  support_in_range.growth_bound_finset_sum fun y _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (h y)

variable [Fintype X]
lemma pushforward_sum_mul_swap (w : Y → nnreal_weighted_index) (r : Y → X) (G : X → nnreal_weighted_index) : ∑ x, pushforward_sum w r x * G x = ∑ y, w y * G (r y) := by
  simp only [pushforward_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_ite_eq_right (r y) fun x => w y * G x

lemma pushforward_sum_norm_le (w : Y → nnreal_weighted_index) (r : Y → X) : ∑ x, norm_from_origin D (pushforward_sum w r x) ≤ ∑ y, norm_from_origin D (w y) := by
  refine (sum_le_sum fun x _ => weight_finset_sum_le_public _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [indicator_of_false hx, zero_mul, norm_zero_normed_cone_structure_2], indicator_of_true rfl, one_mul]
end

lemma double_sum_product_bound_circuit_complexity_encoding_2 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → nnreal_weighted_index} {M : A → B → nnreal_weighted_index}
    (hL : ∑ a, norm_from_origin D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, norm_from_origin D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, norm_from_origin D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, norm_from_origin D (L a * M a b) ≤ ∑ a, norm_from_origin D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => weight_mul_le_circuit_complexity_encoding).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (norm_nonneg_normed_cone_structure_2 _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma card_weighted_sum_bound {A : Type} [Fintype A] {g m : ℕ} {f : A → nnreal_weighted_index} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, norm_from_origin D (f a) ≤ 2 ^ m) : ∑ a, norm_from_origin D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma height_mul_le_pow {a b : nnreal_weighted_index} {c m : ℕ} (ha : norm_from_origin D a ≤ 2 ^ c) (hb : norm_from_origin D b ≤ 2 ^ m) :
    norm_from_origin D (a * b) ≤ 2 ^ (c + m) :=
  weight_mul_le_circuit_complexity_encoding.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (norm_nonneg_normed_cone_structure_2 _ _) (by positivity))

lemma function_pair_product_bound {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → nnreal_weighted_index}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, norm_from_origin D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, norm_from_origin D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, norm_from_origin D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_prod_distrib_finite]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg_normed_cone_structure_2 _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_comm_three_folds (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma sum_split_product_index (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace tensor_rank
variable {X Y Y' J : Type} {n : ℝ}
lemma nonneg_order_subring {T : X → Y → nnreal_weighted_index} (h : tensor_rank n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma sum_not_inl_is_inr [Fintype Y'] {T : X → Y × Y' → nnreal_weighted_index} (h : tensor_rank n T) : tensor_rank n fun x y => ∑ b, T x (y, b) :=
  (tensor_rank.growth_bound_finset_sum (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma le_mul_right_mono {T : X → Y → nnreal_weighted_index} (h : tensor_rank n T) (f : Y → nnreal_weighted_index) : tensor_rank n fun x y => T x y * f y :=
  (h.mul (tensor_rank.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → nnreal_weighted_index) (B : Y → nnreal_weighted_index) (j : Y → J) : tensor_rank (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => is_unit_of_is_unit_submodule (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_ite_eq_right (j y) fun m => A m x * B y).symm⟩
end tensor_rank

lemma matrix_rank_subadditivity_circuit_complexity_encoding_2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.min_formula {dual_pair_separation : Frame} {i i' j h : ℕ} (hF : dual_pair_separation.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ dual_pair_separation.H (j - 1) ≤ h ∧ h ≤ dual_pair_separation.H j :=
  ⟨hF.1.trans e, (hF.sub_2 e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma flat_endpoint_height_equal {dual_pair_separation : Frame} {i k h : ℕ} {w : nnreal_weighted_index} (hF : dual_pair_separation.Flat i (i + k) h) (he : support_in_range 0 i w) :
    eval_with_bound dual_pair_separation.H (i + k) w = eval_with_bound dual_pair_separation.H i w := by
  have all j (hj : j ≤ k) : eval_with_bound dual_pair_separation.H (i + j) w = eval_with_bound dual_pair_separation.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.min_formula (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact trunc_stable_when_H_increases h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
