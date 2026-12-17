module

public import Proofs.subrelation_dominates

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.OrderDual

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem zero_dominates [Nonempty V] (T : (∀ v, Y v) → ℚ) : integer_representable (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [tensor_contraction]⟩

theorem sum_of_satisfying_functions {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ} {T : ι → (∀ v, Y v) → ℚ}
    (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h : ∀ i, integer_representable (S i) (T i)) :
    integer_representable (∑ i, S i) (∑ i, T i) := by
  refine (integer_representable.divisible_sum (W := fun _ => Y) h).trans
    (integer_representable.sub_2 (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [dependent_sum_decomposition_entropy_decomposition_determinant, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have log_height_bound_2 : dependent_single_component (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold dependent_single_component
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [log_height_bound_2]
  by_cases h0 : T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem transfer_with_measures {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : approximation_property_entropy_decomposition_determinant_3 θ acc J H S T) (φ : ι → (∀ v, X' v) → ∀ v, X v)
    (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i)) (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, integer_representable Q T → integer_representable (∑ i, fun x => Q (φ i x) * m i x) T') :
    approximation_property_entropy_decomposition_determinant_3 θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, W, left_kernel_of_one_minus_eps, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) (b : ℝ) (x : ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x) * m i x| ≤ b * M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x) * m i x, c, fun x => ∑ i, W (φ i x) * w i x, left_kernel_of_one_minus_eps,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, h_remainder_bound, morphism_evaluation_at_points⟩ := (hR k).1
    refine ⟨q, hq, h_remainder_bound.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans h_remainder_bound) hM1), ?_⟩
    convert hres _ morphism_evaluation_at_points using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.lam_ge_1) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]

def conv_finset_prod_bound {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem multilinear_decomposition_sum (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    power_sum_product_bound n (S + R) = ∑ s : Finset (Fin n), fun x => conv_finset_prod_bound s S x * conv_finset_prod_bound sᶜ R x := by
  funext x
  simp only [power_sum_product_bound, conv_finset_prod_bound, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _

theorem integral_of_restriction {n : ℕ} (s : Finset (Fin n)) {R : (∀ v, X v) → ℚ} (hR : Integral R) :
    Integral (conv_finset_prod_bound s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [conv_finset_prod_bound, hr]⟩

theorem restriction_sum_exp_bound (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(conv_finset_prod_bound sᶜ R x : ℝ)| ≤ Real.exp (parameter_q_positive R * n) := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) fun i => |(R fun v => x v i : ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [conv_finset_prod_bound, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [abs_le_sum_abs R fun v => x v i, Real.add_one_le_exp (parameter_q_positive R)]

def eventually_proj_converges (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem eventually_proj_converges.disjoint_support_preserves_approximation {T R : (∀ v, X v) → ℚ} (h : eventually_proj_converges T R) {n : ℕ} {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, integer_representable (Q s) fun x => conv_finset_prod_bound s T x * conv_finset_prod_bound sᶜ R x) : integer_representable (∑ s, Q s) (power_sum_product_bound n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [multilinear_decomposition_sum]
  refine sum_of_satisfying_functions (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v

theorem restriction_embedding_reindex {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    conv_finset_prod_bound (univ.map a) S x = power_sum_product_bound k S fun v j => x v (a j) := prod_map ..

theorem embedding_approximation_transfer {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : integer_representable Q (power_sum_product_bound k T)) :
    integer_representable (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * conv_finset_prod_bound (univ.map a)ᶜ R x)
      fun x => conv_finset_prod_bound (univ.map a) T x * conv_finset_prod_bound (univ.map a)ᶜ R x := by
  refine (integer_representable.sub' (T := kronecker_2 Q (conv_finset_prod_bound (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.kronecker_2 (integer_representable.Le_refl _)).trans (integer_representable.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [restriction_embedding_reindex, kronecker_2]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi

def approximating_set (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => conv_finset_prod_bound s S x * if s.card = k then conv_finset_prod_bound sᶜ R x else 0

theorem sum_over_cardinality_layers (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    power_sum_product_bound n (S + R) x = ∑ k : Fin (n + 1), approximating_set n k S R x := by
  simp only [multilinear_decomposition_sum, approximating_set, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card < n + 1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]

theorem eventually_proj_converges.disjoint_support_cardinality_layer_bound [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : eventually_proj_converges T R) (hR : Integral R) {n k : ℕ}
    (hk : k ≤ n) {θ acc J H : ℝ} (hA : approximation_property_entropy_decomposition_determinant_3 θ acc J H (power_sum_product_bound k S) (power_sum_product_bound k T)) :
    approximation_property_entropy_decomposition_determinant_3 θ (acc * Real.exp (parameter_q_positive R * n)) J (H * Real.exp (parameter_q_positive R * n)) (approximating_set n k S R) (power_sum_product_bound n (T + R)) := by
  have ha : ∀ s : Finset (Fin n), ∃ a : Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs : s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := transfer_with_measures (T' := power_sum_product_bound n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then conv_finset_prod_bound sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (sum_abs_nonneg_summation_exp_bounds R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (restriction_sum_exp_bound n R x)) fun Q hQ => h.disjoint_support_preserves_approximation fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← restriction_embedding_reindex, ha s hs]
    · simp
  · split_ifs
    exacts [integral_of_restriction _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs : s.card = k
    · simpa only [ha s hs, hs, ite_true] using embedding_approximation_transfer (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact zero_dominates _

theorem integral_k_variable_approximation [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (k : ℕ) (θ : ℝ) : approximation_property_entropy_decomposition_determinant_3 θ 0 (Fintype.card (∀ v, X v)) (parameter_q_positive T ^ k) S (power_sum_product_bound k T) := by
  classical
  have house_one_le_one_house_function_and_theta_polynomials : bounded_approximation_entropy_decomposition_determinant (parameter_q_positive T ^ k) (power_sum_product_bound 0 T) (power_sum_product_bound k T) := bounded_approximation_entropy_decomposition_determinant.relation_pow_monotone hT h0 (abs_le_sum_abs T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨integer_representable.bounded_approx_left_compose ?_ house_one_le_one_house_function_and_theta_polynomials, fun x => ?_⟩, fun x => ?_⟩
  · refine integer_representable.sub_2 (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [power_sum_product_bound, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := house_one_le_one_house_function_and_theta_polynomials.lam_ge_1
    by_cases hx : x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast : ℚ → ℝ)]

end entropy_decomposition_determinant.OrderDual
