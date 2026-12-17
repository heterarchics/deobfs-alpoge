import Proofs.lex_valuation_decomposition

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : extended_valuation_family l D z c) {a ρ : PadicAlgCl p} (h : good_sequence_properties c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valuation_composition_identity_valuation_approximation_graph (g : F) : log_cubed_bound (prod_X_over_list H h o g) = log_cubed_bound (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (valuation_def_properties H h o hg).2.1

theorem valuation_integer_characterization {g : F} (hg : g ≠ 0) {n : ℤ} (hn : subexponential_growth H a ρ o g n) : valuation_int_part (prod_X_over_list H h o g) = n :=
  (valuation_def_properties H h o hg).2.2.2 n hn

theorem valuation_of_embedding_is_zero (t : K) : valuation_int_part (prod_X_over_list H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact valuation_functions_zero_at_zero.2
  · exact valuation_integer_characterization H h o ((map_ne_zero _).2 ht) (has_valuation_shift_embedding H o t)

theorem valuation_bound_transfer_valuation_approximation_graph {x : F} (hx : H.v a ρ x < 1) : prod_X_over_list H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), valuation_order_via H h0 one_ne_zero, map_one, identity_has_trivial_components.1] at hx
  rw [← not_le, order_characterization_via_components one_ne_zero (valuation_nonzero_on_nonzero _ h0), valuation_composition_identity_valuation_approximation_graph, identity_has_trivial_components.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem valuation_order_hom_mul (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : valuation_int_part (w (s ^ n)) = n * valuation_int_part (w s) := by
  induction n using Int.induction_on with
  | zero => simp [identity_has_trivial_components.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ (zpow_ne_zero _ hs)) (valuation_nonzero_on_nonzero _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ (zpow_ne_zero _ hs)) (valuation_nonzero_on_nonzero _ (inv_ne_zero hs))).2, ih,
      (valuation_inverse_negates w hs).2]; ring

theorem approximation_step_one_valuation_approximation_graph (g : F) (hg : prod_X_over_list H h o g ≤ 1) : ∃ t : K, prod_X_over_list H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have permuted_u_nonzero : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := z_minus_embedding_nonzero H h a
  have group_span_via_action : valuation_int_part (prod_X_over_list H h o (z - ι a)) ≠ 0 := by
    rw [valuation_integer_characterization H h o s0 (has_valuation_shift_linear H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := ite_one_zero H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧ prod_X_over_list H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, valuation_bound_transfer_valuation_approximation_graph H h o (hx a ρ h), by simp⟩) ?_ ?_ g permuted_u_nonzero
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : prod_X_over_list H h o (ι t) * prod_X_over_list H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, valuation_near_one_implies_unit_valuation _ hx, mul_one]
    have e2 := (components_additive_under_multiplication (valuation_nonzero_on_nonzero (prod_X_over_list H h o) t0) (valuation_nonzero_on_nonzero (prod_X_over_list H h o) (zpow_ne_zero n s0))).2
    rw [e1, identity_has_trivial_components.2, valuation_of_embedding_is_zero, valuation_order_hom_mul _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right group_span_via_action
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (prod_X_over_list H h o (ι (a - α))) (prod_X_over_list H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valuation_nonzero_on_nonzero _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ valuation_of_embedding_is_zero H h o _) group_span_via_action
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valuation_nonzero_on_nonzero _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, valuation_near_one_implies_unit_valuation _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := valuation_near_one_implies_unit_valuation _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem valuation_represented_by_embedding (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases permuted_u_nonzero : g = 0
  · exact ⟨0, by simp [permuted_u_nonzero]⟩
  refine ite_one_zero H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, derivation_valuation_shift_formula H h α⟩)
    (fun x hx => ⟨1, by rw [valuation_near_one_implies_unit_valuation _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g permuted_u_nonzero
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (stabilized_up_to_n c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev residue_ball_data : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def residue_ball_data.residue_ball_center (d : residue_ball_data a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem residue_ball_data.sc_filter (d : residue_ball_data a ρ pick) : good_sequence_properties c (residue_ball_data.residue_ball_center pick d) ρ ∧ ‖a - residue_ball_data.residue_ball_center pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [residue_ball_data.residue_ball_center]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def residue_ball_data.make_residue_ball_data (b : K) : residue_ball_data a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (triangular_map _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def residue_ball_data.base_weighted_sum (d : residue_ball_data a ρ pick) : Valuation F Γ := prod_X_over_list H (residue_ball_data.sc_filter h pick h1 d).1 (Option.isNone d)

include h2 in
theorem residue_ball_data.derivation_finite_sum_bound (g : F) (hg : g ≠ 0) : (Function.support fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g)).Finite ∧
    ∑ᶠ d, valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g) = 0) →
      (Function.support fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g)).Finite ∧ ∑ᶠ d, valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine ite_one_zero H h (fun g => (Function.support fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g)).Finite ∧
    ∑ᶠ d, valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d g) = 0) (fun t _ => zero _ fun d => valuation_of_embedding_is_zero H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg valuation_int_part (valuation_near_one_implies_unit_valuation (residue_ball_data.base_weighted_sum H h pick h1 d)
      (valuation_bound_transfer_valuation_approximation_graph H (residue_ball_data.sc_filter h pick h1 d).1 _ (hx _ _ (residue_ball_data.sc_filter h pick h1 d).1)))).trans identity_has_trivial_components.2) ?_ ?_ g hg
  · have e : ∀ d, valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - residue_ball_data.residue_ball_center pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - residue_ball_data.residue_ball_center pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      valuation_integer_characterization H (residue_ball_data.sc_filter h pick h1 d).1 _ (z_minus_embedding_nonzero H h α) (has_valuation_shift_linear H (residue_ball_data.sc_filter h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d (z - ι α))) ⊆
          ({none, residue_ball_data.make_residue_ball_data pick h1 h2 α} : Finset (residue_ball_data a ρ pick)) := by
        rintro (_ | ⟨b, hb, matrix_dim⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [residue_ball_data.make_residue_ball_data, hα, h2 _ _ this, matrix_dim]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [residue_ball_data.make_residue_ball_data, hα]), e, e]
      simp [residue_ball_data.make_residue_ball_data, residue_ball_data.residue_ball_center, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, matrix_dim⟩)
      · simp [e, residue_ball_data.residue_ball_center, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((triangular_map α b a).trans (max_le hn.le hb))
        simp [e, residue_ball_data.residue_ball_center, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d (x * y))) =
        fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d x) + valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ hx) (valuation_nonzero_on_nonzero _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d x⁻¹)) = fun d => -valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d x) :=
      funext fun d => (valuation_inverse_negates _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem residue_ball_data.size (d : residue_ball_data a ρ pick) (g : F) : log_cubed_bound (residue_ball_data.base_weighted_sum H h pick h1 d g) = log_cubed_bound (H.v a ρ g) := by
  rw [H.T_r_determine_point a ρ _ ρ h (residue_ball_data.sc_filter h pick h1 d).1 rfl (residue_ball_data.sc_filter h pick h1 d).2]
  exact valuation_composition_identity_valuation_approximation_graph H _ _ g

include h2 in
theorem residue_ball_data.residue_ball_approximation (g : F) (hg : ∀ d, residue_ball_data.base_weighted_sum H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, residue_ball_data.base_weighted_sum H h pick h1 none (g - ι t) < 1 := approximation_step_one_valuation_approximation_graph H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have permuted_u_nonzero : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have residue_ball_center : ∀ d, residue_ball_data.base_weighted_sum H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : residue_ball_data.base_weighted_sum H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, valuation_int_part (residue_ball_data.base_weighted_sum H h pick h1 d (ι t)) = 0 := fun d => valuation_of_embedding_is_zero H _ _ t
    rw [order_characterization_via_components (valuation_nonzero_on_nonzero _ t0) one_ne_zero, residue_ball_data.size, o] at h0 ⊢
    exact h0
  rw [order_characterization_via_components one_ne_zero (valuation_nonzero_on_nonzero _ permuted_u_nonzero), identity_has_trivial_components.1] at hn
  rw [← not_le, order_characterization_via_components one_ne_zero (valuation_nonzero_on_nonzero _ permuted_u_nonzero), identity_has_trivial_components.1, identity_has_trivial_components.2, residue_ball_data.size, not_or, not_and, not_le] at ht
  have relative_measure_of_cell_submodule := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := residue_ball_data.derivation_finite_sum_bound H h pick h1 h2 _ permuted_u_nonzero
  have := single_le_finsum none f fun d => (sign_characterization_via_opaque_functions (valuation_nonzero_on_nonzero _ permuted_u_nonzero) ((residue_ball_data.size H h pick h1 d _).trans relative_measure_of_cell_submodule.symm)).1
    (Valuation.map_sub_le _ (hg d) (residue_ball_center d))
  exact absurd (ht.2 relative_measure_of_cell_submodule) (not_lt.2 (s ▸ this))

def residue_ball_data.star : complex_structure_derivation_valuation_complex p K F D where
  Dir := residue_ball_data a ρ pick
  base_valuation := H.v a ρ
  w := residue_ball_data.base_weighted_sum H h pick h1
  δ0 := H.δ a
  δ d := H.δ (residue_ball_data.residue_ball_center pick d)
  small := by
    have := derivation_valuation_strictly_monotone H.tovaluation_family_structure a ρ (s := (p : K)) (t := 1) (by
      rw [padic_algcl_prime_norm_valuation_approximation_graph, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  valuation_int_zero := H.real a ρ
  size := residue_ball_data.size H h pick h1
  const d t := valuation_of_embedding_is_zero H _ _ t
  scale := valuation_represented_by_embedding H h
  value d g hg := approximation_step_one_valuation_approximation_graph H _ _ g hg
  fin g := by
    by_cases permuted_u_nonzero : g = 0
    · simp [permuted_u_nonzero, valuation_functions_zero_at_zero.2]
    · exact (residue_ball_data.derivation_finite_sum_bound H h pick h1 h2 g permuted_u_nonzero).1
  sum g := by
    by_cases permuted_u_nonzero : g = 0
    · simp [permuted_u_nonzero, valuation_functions_zero_at_zero.2]
    · exact (residue_ball_data.derivation_finite_sum_bound H h pick h1 h2 g permuted_u_nonzero).2
  regular := residue_ball_data.residue_ball_approximation H h pick h1 h2
  alpha_idempotent_on_projection := H.ap a ρ h
  ap d := valuation_satisfies_property_valuation_approximation_graph H _ _
  compat d := H.compat a _ ρ h (residue_ball_data.sc_filter h pick h1 d).1 (residue_ball_data.sc_filter h pick h1 d).2
end Star

theorem nonempty_star_instance {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : good_sequence_properties (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (stabilized_up_to_n (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (local_pick_structure A j a ρ pick) := by
  refine ⟨{
    S := residue_ball_data.star (A.H j) h pick h1 h2
    shift_by_neg_mean := residue_ball_data.residue_ball_center pick
    top := none
    make_residue_ball_data := residue_ball_data.make_residue_ball_data pick h1 h2
    base_valuation := rfl
    side := fun d => ⟨?_, rfl⟩
    shift_by_neg_mean_2 := rfl
    h_pick_property := fun b hb => by rw [residue_ball_data.make_residue_ball_data, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : log_valuation_approximation A j (residue_ball_data.residue_ball_center pick d) ρ (Option.isNone d) (residue_ball_data.base_weighted_sum (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := valuation_def_properties (A.H j) (residue_ball_data.sc_filter h pick h1 d).1 (Option.isNone d) hg
      rw [subexponential_growth, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = residue_ball_data.make_residue_ball_data pick h1 h2 b
      rw [residue_ball_data.make_residue_ball_data, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
