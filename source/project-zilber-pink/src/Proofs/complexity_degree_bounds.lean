module

public import Proofs.tensor_expansion_bounds
public import Proofs.sign_decomposition_transfer

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G closed_ball_in_X seminorm_structure N X : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype seminorm_structure]
  [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : tensor_decomposition_data H G seminorm_structure ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.base_change_data D j (j + 1)) (hd : expressible_by_small_circuit 1 T.subsequence_convergence) (boolean_component_weight : ∀ v, expressible_by_small_circuit 1 (T.type_one_condition v))
    (hF : parameter_size_constraints_complexity_degree_bounds H G closed_ball_in_X seminorm_structure ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : closed_ball_in_X × N ≃ bool_vec l) (v₀ : H)
    (i₀ : G)
    (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X seminorm_structure ((Bool × Fin β) × N) (bool_vec l)) {fl : G → Equiv.Perm H} (hc : analytic_connection_data fl)
    (hβ : 0 < β)
    {B : partition_block X J z} {I : X → Prop} (hB : B.Spec lo hi acc I)
    {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : closed_ball_in_X → _), T.multivariate_eval fl κ s x = B.product_eval lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : parameter_tuple_circuit_complexity_encoding}
    (h1 : p.e + 2 * card closed_ball_in_X ≤ acc * κ) (h2 : lo * card closed_ball_in_X ≤ p.b) (h3 : p.ζ + lo * card closed_ball_in_X ≤ hi * κ)
    (h4 : 804 * lift_mul_invariance (card closed_ball_in_X) R σ ≤ p.m) :
    ∃ A : bounded_approximation_arrays.group_assignment_family (boolean_formula l) H G β ld, bounded_approximation_arrays.group_local_consistency D j p fl π A ∧
      ∀ s v, matrix_transform_vanishing ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l +
        400404 * lift_mul_invariance (card closed_ball_in_X) R σ) (A s v) := by
  obtain ⟨A, hA, hP⟩ := tensor_existence_with_bound ε v₀ i₀ e hd boolean_component_weight hF hc hβ
  refine ⟨A, ?_, hP⟩
  intro x
  have hN : ∀ s, p_adic_norm_formula D (B.product_eval lo hi j κ I (fun b => toX (tensor_product_bound_product ε x b)) s) ≤ 2 ^ p.m := fun s => by
    rw [← hT]
    exact ((valuation_bound_at_level hd boolean_component_weight hF fl s (ι := Unit ⊕ closed_ball_in_X × (H × (Bool × Fin β) × N))
      (X := fun a b k => a (.inr (b, k))) fun _ _ => depends_on_single_coord.projection_2 _).ball_bounds hV
      (Sum.elim (fun _ => 0) fun q => tensor_product_bound_product ε x q.1 q.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  convert main_theorem_spec_property hB h1 h2 h3 _ hN using 1
  · simp only [hI, tensor_product_bound_product]
    exact ⟨fun h b v t i => by rw [h], fun h v t => funext fun w => by
      obtain ⟨⟨b, i⟩, rfl⟩ := ε.surjective w; exact h b v t i⟩
  · funext s
    exact (hA x s).trans (hT s _)
end

lemma span_implies_translations {k d : ℕ} {g : Fin d → bool_vec k} (h : Submodule.span zmod_two (Set.range g) = ⊤) :
    analytic_connection_data fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' boolean_component_weight
  have key : ∀ a ∈ Submodule.span zmod_two (Set.range g), ∀ w, Q (w + a) ↔ Q w := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hQ · i)
    | zero => simp
    | add x y _ _ hx hy => intro w; rw [← add_assoc, hy, hx]
    | smul c x _ hx =>
      intro w
      rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl <;> simp [hx]
  simpa using (key (v' - v) (by simp [h]) v).2 boolean_component_weight

@[reducible] def make_val_from_sign_int (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma val_satisfies_property (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (make_val_from_sign_int j φ).compatibility_condition_extension_data_boundedness j φ :=
  ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩

def bound_formula_complexity_degree_bounds (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def large_bound_formula (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (bound_formula_complexity_degree_bounds h d β ld + 2))

lemma bound_on_product_function {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    lift_mul_invariance m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * theta_log_map (2 ^ l)) := by
  rw [lift_mul_invariance, theta_log_map, Nat.log_pow (by norm_num), ← h]
  calc _ ≤ m * ((c + 2) * n * (l + 1)) * (4 * (l + 1) ^ 2) := by
        gcongr <;> nlinarith [Nat.mul_le_mul (le_refl (c * n)) (Nat.le_add_left 1 l),
          Nat.mul_le_mul (show 1 ≤ n by omega) (le_refl (l + 1))]
    _ = _ := by ring

lemma linear_pi_bound {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have hq : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (by nlinarith)
  have hm := Nat.lt_mul_div_succ m hc
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c hq]

lemma arithmetic_inequality_with_division {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C * n) h1, Nat.mul_le_mul_right K h1,
    Nat.mul_le_mul_right (κ * K) h2, Nat.mul_le_mul_right (n * κ * K) hC]
lemma approx_le_div {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C' * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C' * n) h1, Nat.mul_le_mul_right (n * m) hC]

lemma nat_mul_div_bound {m n c : ℕ} (hn : 20 ≤ n) :
    m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have hq := Nat.div_mul_le_self m (4 * c)
  have h5 : 2 * (5 + n / 4) ≤ n := by omega
  nlinarith [Nat.mul_le_mul_left m h5, Nat.mul_le_mul_right n hq]

lemma exists_threshold_exponential_bound (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n →
    (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, hb₀⟩ := @polynomial_dominated_by_exponential Val.multiplicative_map_preserves_nilpotent 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => ?_⟩
  have h1 : (4 * b₀ + 4 * b + 4) * S ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hn
  have a1 := Nat.mul_le_mul_left (4 * b₀ + 4) hS
  have a2 := Nat.mul_le_mul_left (4 * b) hS
  have h2 : 4 * b₀ + 4 ≤ n := by nlinarith
  have h3 : n ≤ 5 * (n / 4) + 2 := by omega
  have h5 : S + 4 * b ≤ n := by nlinarith
  calc _ = (S + 4 * b) * n + 4 := by ring
    _ ≤ n * n + n * n := by nlinarith [Nat.mul_le_mul_right n h5]
    _ ≤ (5 * (n / 4) + 2) ^ 3 := by
      nlinarith [Nat.mul_le_mul h3 h3,
        Nat.mul_le_mul_right ((5 * (n / 4) + 2) * (5 * (n / 4) + 2))
          (by omega : 2 ≤ 5 * (n / 4) + 2)]
    _ ≤ 2 ^ (n / 4) := hb₀ _ (by omega)

lemma exists_assignment_with_strategy {Q H G seminorm_structure L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype seminorm_structure] [Fintype L]
    [Fintype Y] [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H}
    {B : Q → partition_block X J z} {I : Q → X → Prop} (hB : ∀ q, (B q).Spec lo hi acc (I q))
    {toX : (H × L → F) → X} (hW : ∀ q j, factorizable_with_finite_types Y fl toX ((B q).t j))
    (nm : cartan_matrix_condition J z ↪ (seminorm_structure → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card seminorm_structure) + (card H + 1) * card L +
      2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.compatibility_condition_extension_data_boundedness j φ → ∀ q,
      ∃ T : tensor_decomposition_data H G seminorm_structure L Y, expressible_by_small_circuit 1 T.subsequence_convergence ∧ (∀ v, expressible_by_small_circuit 1 (T.type_one_condition v)) ∧
        ∀ (closed_ball_in_X : Type) [Fintype closed_ball_in_X] (κ : ℕ) s (x : closed_ball_in_X → _),
        T.multivariate_eval fl κ s x = (B q).product_eval lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, hφ, hT⟩ := extension_of_sign_type_map (T := Q × Option H)
    (A := ((filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) ⊕ H × L) ⊕ ((filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) ⊕ L ⊕ (Bool × G) × Y))
    (fun t w => t.2.elim (compute_first_component lo hi (B t.1) (I t.1) toX nm fun k => w (.inl k))
      fun v => compute_second_component (B t.1) nm v₀ (A t.1) v fun k => w (.inr k)) (by
      simp
      nlinarith [ha])
  refine ⟨φ, fun v => ?_, fun V j hV q =>
    ⟨mk_interval lo hi (B q) (I q) toX nm v₀ (A q) j, ?_, fun v => ?_,
    fun closed_ball_in_X _ κ s x => equals_B lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, o⟩, u, hu⟩ := hφ v
    rw [hu]
    rcases o with _ | w
    · exact bounded_component_complexity_degree_bounds_2 lo hi (B q) (I q) toX nm h1 h2 fun k => u (Sum.inl k)
    refine bounded_component_complexity_degree_bounds_3 (B q) nm v₀ (A q) (fun j => ?_) w fun k => u (Sum.inr k)
    have := (hB q).1 j
    exact abs_le.2 ⟨by omega, by omega⟩
  · exact measurable_congr_circuit_complexity_encoding ((hT V j hV (q, none)).comp (g := fun u => Sum.elim u 0)
      fun k => by rcases k with k | k; exacts [depends_on_single_coord.projection_2 _, depends_on_single_coord.const _]) fun u => rfl
  · exact measurable_congr_circuit_complexity_encoding ((hT V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u)
      fun k => by rcases k with k | k; exacts [depends_on_single_coord.const _, depends_on_single_coord.projection_2 _]) fun u => rfl

lemma exists_strategy_from_specification [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.base_change_data D j (j + 1)) {T : tensor_decomposition_data H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : expressible_by_small_circuit 1 T.subsequence_convergence) (boolean_component_weight : ∀ v, expressible_by_small_circuit 1 (T.type_one_condition v)) (v₀ : H) (i₀ : G)
    {fl : G → Equiv.Perm H} (hc : analytic_connection_data fl) (hβ : 0 < β)
    {B : partition_block X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X}
    (hT : ∀ (closed_ball_in_X : Type) [Fintype closed_ball_in_X] (κ : ℕ) s (x : closed_ball_in_X → _),
      T.multivariate_eval fl κ s x = B.product_eval ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : large_bound_formula (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : circuit_complexity_encoding.bounded_approximation_arrays.group_assignment_family (boolean_formula l) H G β ld,
      circuit_complexity_encoding.bounded_approximation_arrays.group_local_consistency D j
        ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * theta_log_map (2 ^ l)⟩ fl π A ∧
        ∀ s v, matrix_transform_vanishing (K * 2 ^ l * theta_log_map (2 ^ l)) (A s v) := by
  obtain ⟨m, hm'⟩ := hm
  have hmn : m * n = 2 ^ l := by rw [hm', mul_comm]
  unfold large_bound_formula at hK
  have hK0 : 0 < K := by omega
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have term_zufvih : K ≤ m := Nat.le_of_mul_le_mul_right (hmn ▸ hl) quadratic_form_real_part_nonnegativity
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  have h_c_sq_bound : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := linear_pi_bound h_c_sq_bound (K := K)
    (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) term_zufvih
  have hu := bound_on_product_function (c := bound_formula_complexity_degree_bounds (card H) (card G) β ld) quadratic_form_real_part_nonnegativity hmn
  have h_pow_ne_zero_2 : 2 ^ l ≤ 2 ^ l * theta_log_map (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold theta_log_map; positivity)
  let ε : Fin m × Fin n ≃ bool_vec l := Fintype.equivOfCardEq (by simpa using hmn)
  obtain ⟨e⟩ : Nonempty (complex_structure_circuit_complexity_encoding (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4))
      ((Bool × Fin β) × Fin n) (bool_vec l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hmn, mul_assoc] using nat_mul_div_bound (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have hF : parameter_size_constraints_complexity_degree_bounds H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (bound_formula_complexity_degree_bounds (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hmn]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ quadratic_form_real_part_nonnegativity)
    · have := Nat.le_mul_of_pos_right (card H) quadratic_form_real_part_nonnegativity
      have := Nat.div_le_self n 4
      simp [bound_formula_complexity_degree_bounds]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * theta_log_map (2 ^ l))
    ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) h_pow_ne_zero_2
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨A, hA, hP⟩ := use hV hd boolean_component_weight hF ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * theta_log_map (2 ^ l)⟩)
    (by simpa [← hmn] using arithmetic_inequality_with_division hK0 hC hκ hn)
    (le_of_eq (by simp only [← hmn, Fintype.card_fin]; ring))
    (by simpa [← hmn] using approx_le_div (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨A, hA, fun s v => degree_monotone_circuit_complexity_encoding (hP s v) (by rw [Fintype.card_fin]; omega)⟩

theorem main_existence_theorem_complexity_degree_bounds_3 {k d β ld b K C C' n J : ℕ} {g : Fin d → bool_vec k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span zmod_two (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (bool_vec k)), DecidablePred
      fun x : bool_vec k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {inv_gamma_mul_eq_one : DecidableEq (bool_vec k)} {iterate_three_eq_compose : Fintype (bool_vec k × Fin d)} {iterate_four_eq_compose : DecidableEq (bool_vec k × Fin d)}
    (h : ∀ π : Equiv.Perm (bool_vec k),
      auxiliary_data_structure_algebraic_number_theory_minkowski (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@tensor_sign_decomposition_2 _ (bool_vec k × Fin d) Pi.instFintype inv_gamma_mul_eq_one iterate_three_eq_compose iterate_four_eq_compose _ (fun p c => cond c (p.1 + g p.2) p.1)
        fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : large_bound_formula (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (left_kernel_of_one_minus_eps : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.compatibility_condition_extension_data_boundedness j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
        ∀ q : bool_vec k,
        ∃ A : circuit_complexity_encoding.bounded_approximation_arrays.group_assignment_family (boolean_formula l) (bool_vec k) (Fin d) β ld,
          circuit_complexity_encoding.bounded_approximation_arrays.group_local_consistency D j
            ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * theta_log_map (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, matrix_transform_vanishing (K * 2 ^ l * theta_log_map (2 ^ l)) (A s v) ∧
          ∀ a, central_idempotent_structure j (j + 1) (A s v a) ∧ p_adic_norm_formula D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * theta_log_map (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (bool_vec k)) = h_fintype_eq from Subsingleton.elim _ _] at h
  choose B hBg hB using fun q : bool_vec k =>
    exists_spec_from_predicate (h (.addRight q)) (le_of_eq (add_mul ..))
  obtain ⟨e⟩ : Nonempty ((Fin β × Fin n → F) ≃ Fin (2 ^ (β * n))) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨scalar_smooth_implies_vector_smooth, hV2⟩ : ∃ scalar_smooth_implies_vector_smooth : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (scalar_smooth_implies_vector_smooth y).2 = (scalar_smooth_implies_vector_smooth y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (e fun p => y ((false, p.1), p.2), e fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [e.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (cartan_matrix_condition J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using left_kernel_of_one_minus_eps)
  have hn1 : 1 ≤ n := by unfold large_bound_formula at hK; omega
  have is_min_on_point := (Nat.mul_le_mul_right n (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β +
    2 * d * ld ≤ large_bound_formula (2 ^ k) d β ld by unfold large_bound_formula; omega)).trans (Nat.mul_le_mul_right n hK)
  obtain ⟨φ, hφ, h_card_two⟩ := exists_assignment_with_strategy (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => transfer_counting_function (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hBg q j)
      (by simp) scalar_smooth_implies_vector_smooth) nm (by nlinarith) (by nlinarith) (by
      simp
      nlinarith [Nat.div_le_self n 4, Nat.mul_le_mul_left (2 ^ k * (2 ^ k + 1)) hn1])
  refine ⟨φ, hφ, fun V D j l hV hD hm hl q => ?_⟩
  have hS : (make_val_from_sign_int j φ).base_change_data D j (j + 1) :=
    fun _ => ⟨le_rfl, j.lt_succ_self, fun v => (hφ v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, hd', hv', h_flat_inequality⟩ := h_card_two _ j (val_satisfies_property j φ) q
  obtain ⟨A, hA, hP⟩ := exists_strategy_from_specification (V := make_val_from_sign_int j φ) hS hd' hv' 0 ⟨0, hd⟩ (span_implies_translations hg) hβ (hB q)
    (toX := fun y v => scalar_smooth_implies_vector_smooth fun l => y (v, l)) h_flat_inequality (π := (· + q))
    (fun y => forall_congr' fun v => hV2 _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨A, hA, fun s v => ⟨expressible_by_small_circuit.lift' (V := make_val_from_sign_int j φ) (fun _ => hV) (hP s v), fun a =>
    ⟨expressible_by_small_circuit.term_soudpy (V := make_val_from_sign_int j φ) (hP s v) hS fun p => a p.1 p.2,
      expressible_by_small_circuit.ball_bounds (V := make_val_from_sign_int j φ) (hP s v) hS fun p => a p.1 p.2⟩⟩⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
