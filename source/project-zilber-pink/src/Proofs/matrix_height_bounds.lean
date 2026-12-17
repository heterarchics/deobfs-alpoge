import Proofs.theta_series_torus_lattice

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix matrix_quadratic_form_bounds

def bounded_rational_matrix_lie_algebra_height_and_submodule {m n : Type} (Y k : ℕ) (M : Matrix m n ℚ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ (Y + 2) ^ k ∧ (z : ℚ) = M i j
section
variable {l m n : Type} {Y a b : ℕ} {A B : Matrix m n ℚ}
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.mono (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y a A) (hab : a ≤ b) : bounded_rational_matrix_lie_algebra_height_and_submodule Y b A := fun i j =>
  (h i j).imp fun _ hz => ⟨hz.1.trans (pow_le_pow_right₀ (by omega) hab), hz.2⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (0 : Matrix m n ℚ) := fun _ _ => ⟨0, abs_zero.trans_le (by positivity), rfl⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.one_2 [DecidableEq m] : bounded_rational_matrix_lie_algebra_height_and_submodule Y 0 (1 : Matrix m m ℚ) := fun i j => by
  by_cases h : i = j
  · exact ⟨1, by simp, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by simp, by simp [h]⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.neg_2 (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y a A) : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (-A) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j
  exact ⟨-z, by rwa [abs_neg], by rw [Int.cast_neg, h2, Matrix.neg_apply]⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.transpose_2 (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y a A) : bounded_rational_matrix_lie_algebra_height_and_submodule Y a Aᵀ := fun i j => h j i
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.smul {z : ℤ} (hz : |z| ≤ (Y + 2) ^ a) (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y b A) : bounded_rational_matrix_lie_algebra_height_and_submodule Y (a + b) ((z : ℚ) • A) := fun i j => by
  obtain ⟨y, h1, h2⟩ := h i j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, Matrix.smul_apply, smul_eq_mul]⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.height_sum_le_bounded_arithmetic_instances_3 [Fintype l] {f : l → Matrix m n ℚ} (h : ∀ k, bounded_rational_matrix_lie_algebra_height_and_submodule Y a (f k)) : bounded_rational_matrix_lie_algebra_height_and_submodule Y (Fintype.card l + a) (∑ k, f k) := fun i j => by
  choose z h1 h2 using fun k => h k i j
  refine ⟨∑ k, z k, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans ?_),
    by simp only [Int.cast_sum, h2, Matrix.sum_apply]⟩
  rw [nsmul_eq_mul, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < Y + 2)).le
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.add (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y a A) (h' : bounded_rational_matrix_lie_algebra_height_and_submodule Y a B) : bounded_rational_matrix_lie_algebra_height_and_submodule Y (2 + a) (A + B) := by
  simpa using bounded_rational_matrix_lie_algebra_height_and_submodule.height_sum_le_bounded_arithmetic_instances_3 (f := ![A, B]) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.mul [Fintype m] {A : Matrix l m ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule Y a A) (h' : bounded_rational_matrix_lie_algebra_height_and_submodule Y b B) : bounded_rational_matrix_lie_algebra_height_and_submodule Y (Fintype.card m + (a + b)) (A * B) := by
  rw [show A * B = ∑ k, of fun i j => A i k * B k j by ext; simp [Matrix.mul_apply, Matrix.sum_apply]]
  refine bounded_rational_matrix_lie_algebra_height_and_submodule.height_sum_le_bounded_arithmetic_instances_3 fun k i j => ?_
  obtain ⟨z, h1, h2⟩ := h i k
  obtain ⟨y, h3, h4⟩ := h' k j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, h4, of_apply]⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.J (g : ℕ) : bounded_rational_matrix_lie_algebra_height_and_submodule Y 0 (J (Fin g) ℚ) := by
  rintro (i | i) (j | j)
  exacts [bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 i j, bounded_rational_matrix_lie_algebra_height_and_submodule.one_2.neg_2 i j, bounded_rational_matrix_lie_algebra_height_and_submodule.one_2 i j, bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 i j]
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.int {z : Matrix m n ℤ} (h : ∀ i j, |z i j| ≤ Y) : bounded_rational_matrix_lie_algebra_height_and_submodule Y 1 (z.map Int.cast) := fun i j =>
  ⟨z i j, by have := h i j; rw [pow_one]; omega, rfl⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.fromBlocks_2 {g r : ℕ} (d : ℚ) {x : matrix_over g ℚ} {v : theta_series_lie_algebra.is_product_function g r ℚ} {v' S c e} (h1 : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • x)) (h2 : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • v))
    (h3 : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • v')) (h4 : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • S)) (h5 : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • c)) (reduction_coordinate_height_dichotomy : bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • e)) :
    bounded_rational_matrix_lie_algebra_height_and_submodule Y a (d • fromBlocks_2 x v v' S c e) := fun i j => by
  have h0 : ∃ z : ℤ, |z| ≤ (Y + 2) ^ a ∧ (z : ℚ) = d • (0 : ℚ) := ⟨0, abs_zero.trans_le (by positivity), by simp⟩
  show ∃ z : ℤ, _ ∧ _ = d • fromBlocks x (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 e) ((g_inverse_lipschitz g r).symm i) ((g_inverse_lipschitz g r).symm j)
  rcases (g_inverse_lipschitz g r).symm i with i | i | i <;> rcases (g_inverse_lipschitz g r).symm j with j | j | j
  exacts [h1 i j, h0, h2 i j, h3 i j, h5 i j, h4 i j, h0, h0, reduction_coordinate_height_dichotomy i j]
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.six_zero_instance {g r q q' : ℕ} {v : theta_series_lie_algebra.is_product_function g r ℤ} {s : neighborhood_structure r ℤ} (h0 : 0 < q) (hq : q ≤ Y) (k_nonneg : 0 < q') (hq' : q' ≤ Y)
    (boolean_component_weight : ∀ i j, |v i j| ≤ Y) (hs : ∀ i j, |s i j| ≤ Y) :
    bounded_rational_matrix_lie_algebra_height_and_submodule Y (2 * Fintype.card (fin_g_coproduct g) + 7) ((2 * q * q * q' : ℚ) • six_zero_instance 1 (scale_integer_matrix q v) (scale_integer_matrix q' s)) := by
  have e : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have e' : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k_nonneg.ne'
  have s1 : ∀ {m n : Type} {a : ℕ} {A : Matrix m n ℚ} (x : ℕ), x ≤ Y + 2 → bounded_rational_matrix_lie_algebra_height_and_submodule Y a A → bounded_rational_matrix_lie_algebra_height_and_submodule Y (1 + a) ((x : ℚ) • A) :=
    fun x hx h => bounded_rational_matrix_lie_algebra_height_and_submodule.smul (z := x) (by rw [pow_one, Nat.abs_cast]; exact_mod_cast hx) h
  have s2 : ∀ (m : Type) [DecidableEq m], bounded_rational_matrix_lie_algebra_height_and_submodule Y (2 * Fintype.card (fin_g_coproduct g) + 7) ((2 * q * q * q' : ℚ) • (1 : Matrix m m ℚ)) :=
    fun m _ => by
      simpa only [mul_smul, Nat.cast_ofNat] using
        (s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (s1 q' (by omega) bounded_rational_matrix_lie_algebra_height_and_submodule.one_2)))).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  have cancellation_mod_three : bounded_rational_matrix_lie_algebra_height_and_submodule Y 4 ((2 * q * q * q' : ℚ) • scale_integer_matrix q v) := by
    convert s1 2 (by omega) (s1 q (by omega) (s1 q' (by omega) (bounded_rational_matrix_lie_algebra_height_and_submodule.int boolean_component_weight))) using 1
    simp only [scale_integer_matrix, smul_smul]
    congr 1
    push_cast
    field_simp
  refine bounded_rational_matrix_lie_algebra_height_and_submodule.fromBlocks_2 _ (s2 _) (cancellation_mod_three.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) ?_ ?_ (s2 _) (s2 _)
  · rw [Matrix.mul_one, smul_neg, ← Matrix.smul_mul, ← transpose_smul]
    exact (cancellation_mod_three.transpose_2.mul (bounded_rational_matrix_lie_algebra_height_and_submodule.J g)).neg_2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  · convert ((s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (bounded_rational_matrix_lie_algebra_height_and_submodule.int hs)))).mono
      (by omega : _ ≤ 2 * Fintype.card (fin_g_coproduct g) + 5)).add
        ((s1 q' (by omega) (((bounded_rational_matrix_lie_algebra_height_and_submodule.int boolean_component_weight).transpose_2.mul (bounded_rational_matrix_lie_algebra_height_and_submodule.J g)).mul (bounded_rational_matrix_lie_algebra_height_and_submodule.int boolean_component_weight))).neg_2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) using 1
    · omega
    · simp only [scale_integer_matrix, smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> field_simp
end

theorem exists_small_basis {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {X : ℕ} (h : bounded_rational_submodule U X) :
    ∃ f : Fin (Module.finrank ℚ (Matrix m n ℚ)) → Matrix m n ℚ, (∀ i, f i ∈ U ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X 1 (f i)) ∧
      ∀ w ∈ U, ∃ x : _ → ℚ, ∑ i, x i • f i = w := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => ?_, fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono ?_ (h2.ge (h hw)))⟩
  · dsimp only
    split_ifs with hi
    · obtain ⟨h3, B, h4, h5⟩ := h1 ⟨i, hi⟩
      exact ⟨h3, h5 ▸ bounded_rational_matrix_lie_algebra_height_and_submodule.int h4⟩
    · exact ⟨U.zero_mem, bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩
theorem linear_map_preserves_span_lie_algebra_height_and_submodule {V M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (f : V → M)
    (hf : ∀ x y (t : ℚ), f x + t • f y = f (x + t • y)) {s : Set V} (h : ∀ x ∈ s, f x ∈ W) :
    ∀ x ∈ Submodule.span ℚ s, f x ∈ W := fun x hx => by
  have h0 : f 0 = 0 := by simpa using hf 0 0 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact h0 ▸ W.zero_mem
  | add x y _ _ hx hy => simpa only [hf, one_smul ℚ y] using W.add_mem hx (W.smul_mem 1 hy)
  | smul t x _ hx =>
    have := hf 0 x t
    rw [h0, zero_add, zero_add] at this
    exact this ▸ W.smul_mem t hx
theorem kernel_small_integer_basis (bounded_integer_linear_systems_result : bounded_integer_linear_systems) (κ : Type) [Fintype κ] (k : ℕ) : ∃ c, ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), bounded_rational_matrix_lie_algebra_height_and_submodule X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, he⟩ := bounded_integer_linear_systems_result κ
  refine ⟨(k + 2) * e, fun ε X A hA x hx => ?_⟩
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have reduction_coordinate_height_dichotomy : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
def extend_negative_coefficient {g r m n : ℕ} (β : Fin m → matrix_over g ℚ) (ω : Fin n → theta_series_lie_algebra.is_product_function g r ℚ) :
    Matrix ((fin_g_coproduct g × fin_g_coproduct g) ⊕ Fin n × fin_g_coproduct g × Fin r) (Fin m ⊕ Fin n × Fin n) ℚ :=
  fromBlocks (of fun p i => ((β i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * β i) p.1 p.2) 0 (of fun p i => (β i * ω p.1) p.2.1 p.2.2)
    (of fun p q => if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0)
theorem block_matrix_kernel_characterization {g r m n : ℕ} (β : Fin m → matrix_over g ℚ) (ω : Fin n → theta_series_lie_algebra.is_product_function g r ℚ) (z) : extend_negative_coefficient β ω *ᵥ z = 0 ↔
    anti_commutes_with_J (∑ i, z (.inl i) • β i) ∧ ∀ j, ∑ l, z (.inr (j, l)) • ω l = (∑ i, z (.inl i) • β i) * ω j := by
  rw [funext_iff, Sum.forall, anti_commutes_with_J, ← Matrix.ext_iff, Prod.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p q => Eq.congr_left ?_) (forall_congr' fun j => ?_)
  · simp only [extend_negative_coefficient, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, transpose_sum, transpose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
  · rw [← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun p q => ?_
    simp only [extend_negative_coefficient, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, add_neg_eq_zero, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
    exact eq_comm
theorem exists_bound_in_span_submodule (bounded_integer_linear_systems_result : bounded_integer_linear_systems) (g r : ℕ) : ∃ c, ∀ (𝔩 : Submodule ℚ (matrix_over g ℚ)) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (X : ℕ),
    bounded_rational_submodule 𝔩 X → bounded_rational_submodule U X → ∀ a ∈ 𝔩, anti_commutes_with_J a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ anti_commutes_with_J a ∧ ∀ w ∈ U, a * w ∈ U) ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X c a} := by
  obtain ⟨c, hc⟩ := kernel_small_integer_basis bounded_integer_linear_systems_result (Fin (Module.finrank ℚ (matrix_over g ℚ)) ⊕
    Fin (Module.finrank ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) × Fin (Module.finrank ℚ (theta_series_lie_algebra.is_product_function g r ℚ))) (Fintype.card (fin_g_coproduct g) + 3)
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (matrix_over g ℚ))) + (c + 1), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := exists_small_basis h1
  obtain ⟨ω, hω, h_omega_ge_half⟩ := exists_small_basis h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_omega_ge_half _ (h4 _ (hω j).1)
  have hA := block_matrix_kernel_characterization β ω
  refine linear_map_preserves_span_lie_algebra_height_and_submodule _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (extend_negative_coefficient β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, reduction_coordinate_height_dichotomy⟩
    obtain ⟨h7, z_sub_x_ne_zero⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, bounded_rational_matrix_lie_algebra_height_and_submodule.height_sum_le_bounded_arithmetic_instances_3 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_omega_ge_half w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← z_sub_x_ne_zero]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_sub_ne_zero, e⟩ := reduction_coordinate_height_dichotomy (.inl i)
      exact e ▸ bounded_rational_matrix_lie_algebra_height_and_submodule.smul h_sub_ne_zero (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.transpose_2.mul (bounded_rational_matrix_lie_algebra_height_and_submodule.J g)).add ((bounded_rational_matrix_lie_algebra_height_and_submodule.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.neg_2.mono (by omega) _ _, bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 p q]

theorem matrix_function_negation {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : scale_integer_matrix q (-z) = -scale_integer_matrix q z := by
  ext
  simp [scale_integer_matrix]

theorem lie_submodule_bound_from_main_result (bounded_integer_linear_systems_result : bounded_integer_linear_systems) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) : lie_submodule_bound := by
  intro g r
  obtain ⟨c, hc⟩ := exists_bound_in_span_submodule bounded_integer_linear_systems_result g r
  refine ⟨Fintype.card (fin_g_coproduct (g + r)) + (Fintype.card (fin_g_coproduct (g + r)) + (2 * Fintype.card (fin_g_coproduct g) + 7 + (Fintype.card (fin_g_coproduct g) + c + 1)) +
    (2 * Fintype.card (fin_g_coproduct g) + 7)), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result _ h A hA => ?_⟩
  have g1 := bounded_rational_matrix_lie_algebra_height_and_submodule.six_zero_instance h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result
  have g2 := bounded_rational_matrix_lie_algebra_height_and_submodule.six_zero_instance (v := -v₀) (s := -s₀) h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero (by simpa using h_sub_ne_zero) (by simpa using eval_sum_result)
  have e1 : six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀) * six_zero_instance 1 (scale_integer_matrix q (-v₀)) (scale_integer_matrix q' (-s₀)) = 1 := by
    rw [(((double_poly_map g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((double_poly_map g r).1 ℚ).2.1]
    simp [matrix_function_negation, make_tuple]
  rw [inv_eq_right_inv e1] at h
  generalize six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀) = G at *
  generalize six_zero_instance 1 (scale_integer_matrix q (-v₀)) (scale_integer_matrix q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (matrix_over (g + r) ℚ)) = W
  clear h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result bounded_integer_linear_systems_result double_poly_map
  have lin : ∀ (t t' u : ℚ) a a' (v v' : theta_series_lie_algebra.is_product_function g r ℚ) S S', G' * submodule_of_sub t a v S * G + u • (G' * submodule_of_sub t' a' v' S' * G) =
      G' * submodule_of_sub (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : matrix_over g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ anti_commutes_with_J a ∧ ∀ w ∈ U, a * w ∈ U) → bounded_rational_matrix_lie_algebra_height_and_submodule X c a → bounded_rational_matrix_lie_algebra_height_and_submodule X 1 v →
      bounded_rational_matrix_lie_algebra_height_and_submodule X 1 S → G' * submodule_of_sub (t : ℚ) a v S * G ∈ W := fun t a v boolean_component_weight S hS ht ha bound_iterated k_leq_R_bound card_le_two_pow_T => by
    have block_matrix_assembly : bounded_rational_matrix_lie_algebra_height_and_submodule X (Fintype.card (fin_g_coproduct g) + c + 1) ((1 : ℚ) • submodule_of_sub (t : ℚ) a v S) := by
      refine bounded_rational_matrix_lie_algebra_height_and_submodule.fromBlocks_2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [bound_iterated.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), k_leq_R_bound.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (k_leq_R_bound.transpose_2.mul (bounded_rational_matrix_lie_algebra_height_and_submodule.J g)).neg_2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), card_le_two_pow_T.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (bounded_rational_matrix_lie_algebra_height_and_submodule.smul (a := 0) ht bounded_rational_matrix_lie_algebra_height_and_submodule.one_2).neg_2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (bounded_rational_matrix_lie_algebra_height_and_submodule.smul (a := 0) ht bounded_rational_matrix_lie_algebra_height_and_submodule.one_2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B le_two_pow_T poly_struct_invariance using (g2.mul block_matrix_assembly).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at poly_struct_invariance
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, boolean_component_weight, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast le_two_pow_T i j, Matrix.ext poly_struct_invariance⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : matrix_over g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ anti_commutes_with_J (0 : matrix_over g ℚ) ∧ ∀ w ∈ U, (0 : matrix_over g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [anti_commutes_with_J], fun w _ => by simp⟩
  obtain ⟨t, a, v, boolean_component_weight, S, hS, e, p1, ⟨b, hb, p2⟩, two_pow_le_ack_three⟩ := (h A).1 hA
  have w_of_EE_identity := linear_map_preserves_span_lie_algebra_height_and_submodule W (fun a => G' * submodule_of_sub 0 a (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 two_pow_le_ack_three)
  have w_of_WEx_identity := linear_map_preserves_span_lie_algebra_height_and_submodule W (fun v => G' * submodule_of_sub 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 (bounded_rational_matrix_lie_algebra_height_and_submodule.int hB) bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2) v (h3 boolean_component_weight)
  have W_cubed_zero := linear_map_preserves_span_lie_algebra_height_and_submodule W (fun S => G' * submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 (bounded_rational_matrix_lie_algebra_height_and_submodule.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem w_of_EE_identity (W.smul_mem 1 w_of_WEx_identity)) (W.smul_mem 1 W_cubed_zero))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this

end theta_series_lie_algebra.lie_algebra_height_and_submodule
