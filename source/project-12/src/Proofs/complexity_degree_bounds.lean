module

public import Proofs.local_factor_complexity_bounds
public import Proofs.sign_type_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G closed_ball_in_X solution_structure_valuation_derivation_core N X : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype solution_structure_valuation_derivation_core] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : tensor_decomposition_data H G solution_structure_valuation_derivation_core ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.valid_encoding_structure_conditional_midpoint_protocol D j (j + 1)) (hd : expressible_by_small_circuit 1 T.subsequence_convergence) (boolean_component_weight : ∀ v, expressible_by_small_circuit 1 (T.lift_modular v))
    (hF : parameter_size_constraints_complexity_degree_bounds H G closed_ball_in_X solution_structure_valuation_derivation_core ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : closed_ball_in_X × N ≃ bool_vec l) (v₀ : H) (i₀ : G)
    (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X solution_structure_valuation_derivation_core ((Bool × Fin β) × N) (bool_vec l)) {fl : G → Equiv.Perm H} (hc : group_action_transitive fl) (hβ : 0 < β)
    {B : partition_block X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : closed_ball_in_X → _), T.multivariate_eval fl κ s x = B.product_eval lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : parameter_tuple_circuit_complexity_encoding}
    (h1 : p.e + 2 * card closed_ball_in_X ≤ acc * κ) (h2 : lo * card closed_ball_in_X ≤ p.b) (h3 : p.ζ + lo * card closed_ball_in_X ≤ hi * κ)
    (h4 : 804 * stdBasis_x (card closed_ball_in_X) R σ ≤ p.m) : ∃ A : bounded_approximation_arrays.group_assignment_family (boolean_formula l) H G β ld, bounded_approximation_arrays.group_local_consistency D j p fl π A ∧
      ∀ s v, matrix_transform_vanishing ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * stdBasis_x (card closed_ball_in_X) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := existence_bounded_decomposition ε v₀ i₀ e hd boolean_component_weight hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × bool_vec l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, norm_from_origin D (B.product_eval lo hi j κ I (fun b => toX (conv_finset_prod_bound ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (nonvanishing_under_val hd boolean_component_weight hF fl s (X := fun (a : H × (Bool × Fin β) × bool_vec l → F) => conv_finset_prod_bound ε fun u t k => a (u, t, k))
      fun _ _ => depends_on_single_coord.block_to_move _).bounded_z_le_R hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (conv_finset_prod_bound ε x b)) := by
    simp only [hI, conv_finset_prod_bound, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert spec_main_theorem hB h1 h2 h3 (fun b => toX (conv_finset_prod_bound ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma add_right_translations_generate {k d : ℕ} {g : Fin d → bool_vec k} (h : Submodule.span zmod_two (Set.range g) = ⊤) :
    group_action_transitive fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' boolean_component_weight
  have key : ∀ a ∈ Submodule.span zmod_two (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : zmod_two, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [boolean_component_weight] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def mk_val_x (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma eval_implies_satisfies (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (mk_val_x j φ).compatibility_condition_extension_data_boundedness j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def bound_formula_complexity_degree_bounds (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def large_bound_formula (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (bound_formula_complexity_degree_bounds h d β ld + 2))

lemma power_of_two_divisibility_inequality {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    stdBasis_x m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * log_cubed_bound (2 ^ l)) := by
  rw [log_cubed_bound, Nat.log_pow one_lt_two, ← h, stdBasis_x]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma g_dominates_double {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma scaled_division_inequality {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma almost_leq_div {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma floor_division_bound {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma exponential_growth_threshold (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @polynomial_le_exponential_eventually Val.valuation_trivial 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma main_construction_lemma {Q H G solution_structure_valuation_derivation_core L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype solution_structure_valuation_derivation_core] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → partition_block X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, factorizable_with_finite_types Y fl toX ((B q).t j))
    (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card solution_structure_valuation_derivation_core) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.compatibility_condition_extension_data_boundedness j φ → ∀ q,
      ∃ T : tensor_decomposition_data H G solution_structure_valuation_derivation_core L Y, expressible_by_small_circuit 1 T.subsequence_convergence ∧ (∀ v, expressible_by_small_circuit 1 (T.lift_modular v)) ∧ ∀ (closed_ball_in_X : Type) [Fintype closed_ball_in_X] (κ : ℕ) s (x : closed_ball_in_X → _),
        T.multivariate_eval fl κ s x = (B q).product_eval lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := exists_sign_type_lift_with_monotonicity (T := Q × Option H) (A := ((weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ H × L) ⊕ (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (compute_first_component lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => compute_second_component (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨mk_interval lo hi (B q) (I q) toX nm v₀ (A q) j,
    measurable_congr_circuit_complexity_encoding ((alg_hom_def V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => measurable_congr_circuit_complexity_encoding ((alg_hom_def V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun closed_ball_in_X _ κ s x => strategy_second_component_equals lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := eval_alg_hom v <;> simp only [e, Option.elim]
    · exact first_component_bounded lo hi (B q) (I q) toX nm h1 h2 _
    · refine second_component_bounded (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [depends_on_single_coord.block_to_move _, depends_on_single_coord.const _]
  · simp only [mk_interval, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [depends_on_single_coord.const _, depends_on_single_coord.block_to_move _]
  · simp only [mk_interval, Option.elim, Sum.elim_inr]

lemma algebraic_witness_existence [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.valid_encoding_structure_conditional_midpoint_protocol D j (j + 1)) {T : tensor_decomposition_data H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : expressible_by_small_circuit 1 T.subsequence_convergence) (boolean_component_weight : ∀ v, expressible_by_small_circuit 1 (T.lift_modular v)) (v₀ : H) (i₀ : G) {fl : G → Equiv.Perm H} (hc : group_action_transitive fl) (hβ : 0 < β)
    {B : partition_block X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (closed_ball_in_X : Type) [Fintype closed_ball_in_X] (κ : ℕ) s (x : closed_ball_in_X → _),
      T.multivariate_eval fl κ s x = B.product_eval ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : large_bound_formula (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : circuit_complexity_encoding.bounded_approximation_arrays.group_assignment_family (boolean_formula l) H G β ld,
      circuit_complexity_encoding.bounded_approximation_arrays.group_local_consistency D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * log_cubed_bound (2 ^ l)⟩ fl π A ∧
        ∀ s v, matrix_transform_vanishing (K * 2 ^ l * log_cubed_bound (2 ^ l)) (A s v) := by
  unfold large_bound_formula at hK
  obtain ⟨m, hm⟩ := hm
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have term_cyjrwf : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) quadratic_form_real_part_nonnegativity
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := g_dominates_double hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) term_cyjrwf
  have hu := power_of_two_divisibility_inequality (c := bound_formula_complexity_degree_bounds (card H) (card G) β ld) quadratic_form_real_part_nonnegativity hm
  have hlg : 2 ^ l ≤ 2 ^ l * log_cubed_bound (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold log_cubed_bound; positivity)
  let ε : Fin m × Fin n ≃ bool_vec l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (complex_structure_circuit_complexity_encoding (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (bool_vec l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using floor_division_bound (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have implies_sieve_eventually : parameter_size_constraints_complexity_degree_bounds H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (bound_formula_complexity_degree_bounds (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ quadratic_form_real_part_nonnegativity)
    · have := Nat.le_mul_of_pos_right (card H) quadratic_form_real_part_nonnegativity
      have := Nat.div_le_self n 4
      simp [bound_formula_complexity_degree_bounds]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * log_cubed_bound (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd boolean_component_weight implies_sieve_eventually ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * log_cubed_bound (2 ^ l)⟩)
    (by simpa [← hm] using scaled_division_inequality hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using almost_leq_div (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => degree_monotone_circuit_complexity_encoding (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem main_theorem_complexity_degree_bounds {k d β ld b K C C' n J : ℕ} {g : Fin d → bool_vec k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span zmod_two (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (bool_vec k)), DecidablePred
      fun x : bool_vec k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {choice_alpha_exponential_bound : DecidableEq (bool_vec k)} {choice_lower_bound : Fintype (bool_vec k × Fin d)} {choice_K_times_bound_choice_cardinality_bounds_2 : DecidableEq (bool_vec k × Fin d)}
    (h : ∀ π : Equiv.Perm (bool_vec k), dyadic_decomposition_property (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@tensor_sign_decomposition_2 _ (bool_vec k × Fin d) Pi.instFintype choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : large_bound_formula (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (left_kernel_of_one_minus_eps : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.compatibility_condition_extension_data_boundedness j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : bool_vec k,
        ∃ A : circuit_complexity_encoding.bounded_approximation_arrays.group_assignment_family (boolean_formula l) (bool_vec k) (Fin d) β ld,
          circuit_complexity_encoding.bounded_approximation_arrays.group_local_consistency D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * log_cubed_bound (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, matrix_transform_vanishing (K * 2 ^ l * log_cubed_bound (2 ^ l)) (A s v) ∧
          ∀ a, support_in_range j (j + 1) (A s v a) ∧ norm_from_origin D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * log_cubed_bound (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (bool_vec k)) = h_fintype_eq from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : bool_vec k => exists_binary_expansion (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨scalar_smooth_implies_vector_smooth, hI⟩ : ∃ scalar_smooth_implies_vector_smooth : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (scalar_smooth_implies_vector_smooth y).2 = (scalar_smooth_implies_vector_smooth y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (term_index_type J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using left_kernel_of_one_minus_eps)
  obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := main_construction_lemma (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => sign_type_decomposition_from_lambda (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) scalar_smooth_implies_vector_smooth) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold large_bound_formula at hK
      have quadratic_form_real_part_nonnegativity : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) quadratic_form_real_part_nonnegativity
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, eval_alg_hom, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (mk_val_x j φ).valid_encoding_structure_conditional_midpoint_protocol D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (eval_alg_hom v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := alg_hom_def _ j (eval_implies_satisfies j φ) q
  obtain ⟨R, r1, r2⟩ := algebraic_witness_existence (V := mk_val_x j φ) ok t1 t2 0 ⟨0, hd⟩ (add_right_translations_generate hg) hβ (hB q)
    (toX := fun y v => scalar_smooth_implies_vector_smooth fun l => y (v, l)) bound_on_bind_one_pow_lie_lattice_entry_bounds (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨expressible_by_small_circuit.lift' (V := mk_val_x j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨expressible_by_small_circuit.pair_sup (V := mk_val_x j φ) (r2 s v) ok fun p => a p.1 p.2,
      expressible_by_small_circuit.bounded_z_le_R (V := mk_val_x j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
