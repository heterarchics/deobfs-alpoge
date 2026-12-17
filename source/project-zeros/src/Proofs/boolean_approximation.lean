module

public import Proofs.finsupp_weight_norm
import Proofs.dyadic_divisibility
import Proofs.determinant_factorization_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical divisibility_determinant_bounds
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def bounded_fiber_count_circuit_complexity_encoding {U : Type} [Fintype U] (σ : ℕ) (st : U → optional_bool) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem rational_approximation_base_case_circuit_complexity_encoding {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : parameter_tuple_circuit_complexity_encoding) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → optional_bool → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (degree_bound_eq : ∀ y, dyadic_rational (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = of_submodule (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      dyadic_rational (-p.b) (g y u (some false)) ∧ dyadic_rational p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.parameter_constraints_modular_lift_approximations h (card U) σ) :
    approx_mod_integer (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, of_submodule (I y u))
      (∑ y, ℓ y * ∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → optional_bool, of_submodule (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → optional_bool,
    of_submodule (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (of_submodule (I y u) : ℚ) =
      ∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (of_submodule (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (boolean_count_partition (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (bounded_state_sum_inequality (g y) (fun u => by
        rw [(hg y u).1, indicator_one_eq_one]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have one_point_weighted_sum_probabilistic_independence_bounds : dyadic_rational 0 (∑ y, ℓ y * Z y) := by
    refine sum_divisibility_determinant_bounds fun y _ => divisibility_downward_closed (divisibility_mul_divisibility_determinant_bounds (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (degree_bound_eq y) (sum_divisibility_determinant_bounds fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [positive_eq_one hs, one_mul]
        exact product_lower_bound_via_valuations (g y) (fun u => by rw [(hg y u).1]; exact denom_zero_is _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [negative_eq_zero hs, zero_mul]; exact zero_divisibility
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma boolean_sum_height_bound {U : Type} [Fintype U] {m u σ : ℕ} (g : U → optional_bool → valuation_and_derivative_properties)
    (hg : ∀ v t, norm_from_origin D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    norm_from_origin D (∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → optional_bool, ∏ v, norm_from_origin D (g v (st v)) := (norm_finset_sum_le_circuit_complexity_encoding _ _).trans (sum_le_sum
        fun st _ => norm_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 _ _)
          (unit_norm_leq_one _)).trans (norm_finset_prod_le_circuit_complexity_encoding _ _)))
    _ = ∏ v, ∑ t, norm_from_origin D (g v t) := sum_prod_distrib_finite fun v t => norm_from_origin D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        norm_nonneg_normed_cone_structure_3 _ _) fun v _ => by
        rw [option_sum_decomposition_divisibility_determinant_bounds, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem iterative_approximation_step_circuit_complexity_encoding {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (L : Y → valuation_and_derivative_properties)
    (I : Y → U → Prop)
    (g : Y → U → optional_bool → valuation_and_derivative_properties) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, support_in_range 0 i (L y))
    (hn : ∑ y, norm_from_origin D (L y) ≤ 2 ^ c) (hg : ∀ y u, smoothness_data_structure D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.parameter_constraints_modular_lift_approximations h u σ) :
    approx_mod_integer (2 / 2 ^ s) (phi_from_scaled H i (∑ y, L y * ∏ u, of_submodule (I y u)))
      (phi_from_scaled H (i + 1) (∑ y, L y * ∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u))) := by
  have h_idempotent_3 : ∀ y, support_in_range i (i + 1) (∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)) := fun y =>
    support_in_range.marginalize fun st _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (support_in_range.prod_finite fun u _ => (hg y u).bounded_complexity_in_range _)
  have hP : ∀ e k, index_in_range H i (e + Finsupp.single i k) ↔ index_in_range H i e := condition_shift_single le_rfl
  have idempotent_trace_decomposition : ∀ {ι : Type} (s : Finset ι) (f : ι → valuation_and_derivative_properties), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => evaluation_finite_sum_circuit_complexity_encoding s f
  have ex : ∀ b : Y → valuation_and_derivative_properties, (∀ y, support_in_range i (i + 1) (b y)) →
      phi_from_scaled H i (∑ y, L y * b y) = ∑ y, phi_from_scaled H i (L y) * ev (b y) := fun b hb => by
    simp only [phi_from_scaled, evaluation_finite_sum_circuit_complexity_encoding]; exact sum_congr rfl fun y _ => evaluation_mul_single_support hP (hb y)
  have hl : ∑ y, |phi_from_scaled H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => abs_partial_sum_bounded hi (hL y)).trans hn
  have exp_nilpotent_intertiner := rational_approximation_base_case_circuit_complexity_encoding (s := s) p (fun y => phi_from_scaled H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => divisibility_downward_closed (partial_sum_valuation_bound hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : norm_from_origin D (∑ y, L y * ∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, norm_from_origin D (L y) * 2 ^ (u * (p.m + 2)) := (norm_finset_sum_le_circuit_complexity_encoding _ _).trans (sum_le_sum
          fun y _ => norm_mul_le_circuit_complexity_encoding.trans (mul_le_mul_of_nonneg_left
            (boolean_sum_height_bound _ (fun v t => (hg y v).norm t) hU) (norm_nonneg_normed_cone_structure_3 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (support_in_range.marginalize fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((h_idempotent_3 y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => support_in_range.prod_finite fun u _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range]
  rw [ex _ h_idempotent_3] at ht
  simp only [idempotent_trace_decomposition, evaluation_mul_circuit_complexity_encoding, ev_of, ev_prod_divisibility_determinant_bounds] at ht ⊢
  exact (exp_nilpotent_intertiner.trans ht).mono (le_of_eq (by ring))

lemma smoothness_data_structure.entropy_weight (p : parameter_tuple_circuit_complexity_encoding) : smoothness_data_structure D i p True fun s => of_submodule (s = none) :=
  ⟨fun _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range, by simp only [option_sum_decomposition_divisibility_determinant_bounds, ev_of]; simp,
    by rw [ev_of]; simp, by rw [ev_of]; simp [zero_divisibility], by rw [ev_of]; simp [zero_divisibility],
    fun _ => (unit_norm_leq_one _).trans (one_le_pow₀ one_le_two)⟩

lemma smoothness_data_structure.mono {p p' : parameter_tuple_circuit_complexity_encoding} {I : Prop} {g : optional_bool → valuation_and_derivative_properties} (h : smoothness_data_structure D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : smoothness_data_structure D i p' I g :=
  ⟨h.bounded_complexity_in_range, h.sum, h.small.trans (by gcongr; norm_num), divisibility_downward_closed h.pole (by omega),
    divisibility_downward_closed h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem matrix_rank_bound_circuit_complexity_encoding_3 {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : search_witness → Prop)
    (T : X → Y → valuation_and_derivative_properties)
    (hT : tensor_rank n T) (he : ∀ x y, support_in_range 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, edge_length e ≤ d) :
    ((Matrix.of fun x y => eval_predicate P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast matrix_rank_bound_via_factorization_divisibility_determinant_bounds_3 (i := i) P T A B hAB fun x y e coroot_commutes_with_other_e =>
          ⟨fun j hj => (he x y e coroot_commutes_with_other_e j hj).2, hd x y e coroot_commutes_with_other_e⟩
    _ ≤ _ := by push_cast; gcongr

theorem cardinality_rank_lower_bound {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, approx_mod_integer (1 / (16 * card X)) (of_submodule (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  rank_lower_bound_from_entry_size A hA hc

namespace tensor_rank
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → valuation_and_derivative_properties}
lemma mono (h : tensor_rank n T) (e : n ≤ n') : tensor_rank n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : tensor_rank n T) (e : ∀ x y, T' x y = T x y) : tensor_rank n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : tensor_rank n T) (f : X' → X) (g : Y' → Y) : tensor_rank n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : tensor_rank n T) : tensor_rank n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → valuation_and_derivative_properties) : tensor_rank 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → valuation_and_derivative_properties) : tensor_rank 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → valuation_and_derivative_properties) : tensor_rank (card X) T :=
  ⟨X, inferInstance, fun m x => of_submodule (m = x), fun m y => T m y, le_rfl,
    fun x y => (indicator_delta_right x fun m => T m y).symm⟩
lemma mul (h : tensor_rank n T) (h' : tensor_rank n' T') : tensor_rank (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', h_coeff_eq_5, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 h_coeff_eq_5 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma sum_finite_index [Fintype J] {T : J → X → Y → valuation_and_derivative_properties} (h : ∀ j, tensor_rank n (T j)) :
    tensor_rank (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma marginalize [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → valuation_and_derivative_properties} (h : tensor_rank n T) :
    tensor_rank n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end tensor_rank

open W (F)
def main_sieve_estimate {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → valuation_and_derivative_properties) : Prop :=
  tensor_rank (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace main_sieve_estimate
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → valuation_and_derivative_properties}
lemma mono (h : main_sieve_estimate sd b T) (e : b ≤ b') : main_sieve_estimate sd b' T :=
  tensor_rank.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : main_sieve_estimate sd b T) (e : ∀ x, T' x = T x) : main_sieve_estimate sd b T' :=
  tensor_rank.congr h fun _ _ => e _
lemma zero_2 : main_sieve_estimate sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma comp_2 {h_mem : Λ' → Bool} (h : main_sieve_estimate sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_mem j = sd i → x j = y j) → g x i = g y i) :
    main_sieve_estimate h_mem b fun x => T (g x) :=
  (tensor_rank.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma reindex_2 {h_mem : Λ' → Bool} (h : main_sieve_estimate sd b T) (r : Λ → Λ') (e : ∀ i, h_mem (r i) = sd i) :
    main_sieve_estimate h_mem b fun x => T fun i => x (r i) :=
  h.comp_2 (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma depends_on (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : main_sieve_estimate sd 0 T := by
  unfold main_sieve_estimate; rw [Real.rpow_zero]
  cases p
  · exact (tensor_rank.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (tensor_rank.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : main_sieve_estimate sd b T) (h' : main_sieve_estimate sd b' T') : main_sieve_estimate sd (b + b') fun x => T x * T' x := by
  unfold main_sieve_estimate; rw [Real.rpow_add two_pos]; exact tensor_rank.mul h h'
lemma prod_finite [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → valuation_and_derivative_properties} (h : ∀ j, main_sieve_estimate sd (b j) (T j)) :
    main_sieve_estimate sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using depends_on (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma marginalize [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → valuation_and_derivative_properties} (p : Λ' → Bool) (h : main_sieve_estimate (Sum.elim sd p) b T) :
    main_sieve_estimate sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (tensor_rank.marginalize (tensor_rank.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma delta_object (i j : Λ) : main_sieve_estimate sd (if sd i = sd j then 0 else 1) fun x => of_submodule (x i = x j) := by
  split_ifs with hs
  · exact depends_on (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : tensor_rank (2 ^ (1 : ℝ)) fun a b : F => (of_submodule (a = b) : valuation_and_derivative_properties) := (tensor_rank.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact prop_to_field_indicator_iff eq_comm
lemma sum_finite_index [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → valuation_and_derivative_properties}
    (h : ∀ j, main_sieve_estimate sd b (T j)) : main_sieve_estimate sd (b + n) fun x => ∑ j, T j x := by
  unfold main_sieve_estimate at h ⊢
  refine (tensor_rank.sum_finite_index h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end main_sieve_estimate

end
end entropy_decomposition_determinant.circuit_complexity_encoding
