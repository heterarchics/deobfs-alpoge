module
public import Proofs.boolean_approximation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def pushforward_sum (w : Y → p_adic_condition) (r : Y → X) (x : X) : p_adic_condition := ∑ y, lift_equiv (x = r y) * w y

lemma preserved_under_comap_circuit_complexity_encoding {w : Y → p_adic_condition} (h : ∀ y, central_idempotent_structure lo hi (w y)) (r : Y → X) (x : X) : central_idempotent_structure lo hi (pushforward_sum w r x) := by
  exact central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun y _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul (h y)

variable [Fintype X]
lemma sum_comap_eq_sum_pushforward (w : Y → p_adic_condition) (r : Y → X) (G : X → p_adic_condition) : ∑ x, pushforward_sum w r x * G x = ∑ y, w y * G (r y) := by
  simp only [pushforward_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact indicator_delta_right (r y) fun x => w y * G x

lemma sum_bound_via_reindexing_circuit_complexity_encoding (w : Y → p_adic_condition) (r : Y → X) : ∑ x, p_adic_norm_formula D (pushforward_sum w r x) ≤ ∑ y, p_adic_norm_formula D (w y) := by
  refine (Finset.sum_le_sum fun x _ => norm_finset_sum_le_circuit_complexity_encoding _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [negative_eq_zero hx, zero_mul, norm_zero_normed_cone_structure_3]) (by simp),
    positive_eq_one rfl, one_mul]
end

lemma double_sum_product_bound_circuit_complexity_encoding_3 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → p_adic_condition} {M : A → B → p_adic_condition}
    (hL : ∑ a, p_adic_norm_formula D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, p_adic_norm_formula D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, p_adic_norm_formula D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, p_adic_norm_formula D (L a * M a b) ≤ ∑ a, p_adic_norm_formula D (L a) * ∑ b, p_adic_norm_formula D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact norm_mul_le_circuit_complexity_encoding
    _ ≤ ∑ a, p_adic_norm_formula D (L a) * 2 ^ m := by gcongr with a; exacts [norm_nonneg_normed_cone_structure_3 _ _, hM a]
    _ = (∑ a, p_adic_norm_formula D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma cardinality_weighted_sum_bound {A : Type} [Fintype A] {g m : ℕ} {f : A → p_adic_condition} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, p_adic_norm_formula D (f a) ≤ 2 ^ m) : ∑ a, p_adic_norm_formula D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, p_adic_norm_formula D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma mul_valuation_add {a b : p_adic_condition} {c m : ℕ} (ha : p_adic_norm_formula D a ≤ 2 ^ c) (hb : p_adic_norm_formula D b ≤ 2 ^ m) :
    p_adic_norm_formula D (a * b) ≤ 2 ^ (c + m) := by
  exact norm_mul_le_circuit_complexity_encoding.trans (by rw [pow_add]; exact mul_le_mul ha hb (norm_nonneg_normed_cone_structure_3 _ _) (by positivity))

lemma pair_function_product_bound {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → p_adic_condition}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, p_adic_norm_formula D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, p_adic_norm_formula D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, p_adic_norm_formula D (M q (a q) (b q)) = ∏ q, ∑ b, p_adic_norm_formula D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => p_adic_norm_formula D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, p_adic_norm_formula D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, p_adic_norm_formula D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg_normed_cone_structure_3 _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma triple_sum_commute (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma curried_sum_reindex (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace tensor_rank
variable {X Y Y' J : Type} {n : ℝ}
lemma s_nonneg {T : X → Y → p_adic_condition} (h : tensor_rank n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma rank_partial_trace [Fintype Y'] {T : X → Y × Y' → p_adic_condition} (h : tensor_rank n T) : tensor_rank n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma Z_mul_right {T : X → Y → p_adic_condition} (h : tensor_rank n T) (f : Y → p_adic_condition) : tensor_rank n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → p_adic_condition) (B : Y → p_adic_condition) (j : Y → J) : tensor_rank (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => lift_equiv (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (indicator_delta_right (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end tensor_rank

lemma matrix_rank_subadditivity_circuit_complexity_encoding_3 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.weight_formula_mid_range {period_domain_seminorm_axiom_bundle : Frame} {i i' j h : ℕ} (hF : period_domain_seminorm_axiom_bundle.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ period_domain_seminorm_axiom_bundle.H (j - 1) ≤ h ∧ h ≤ period_domain_seminorm_axiom_bundle.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.sub_2 e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma flat_height_constant {period_domain_seminorm_axiom_bundle : Frame} {i k h : ℕ} {w : p_adic_condition} (hF : period_domain_seminorm_axiom_bundle.Flat i (i + k) h) (he : central_idempotent_structure 0 i w) :
    phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + k) w = phi_from_scaled period_domain_seminorm_axiom_bundle.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.weight_formula_mid_range (j := i + k) (by omega) (by omega)
    rw [← add_assoc, partial_sum_stabilizes h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.sub_2 le_rfl (by omega) (by omega))]

end
end entropy_decomposition_determinant.circuit_complexity_encoding
