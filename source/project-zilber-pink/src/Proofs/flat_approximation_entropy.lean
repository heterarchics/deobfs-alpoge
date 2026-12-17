module

public import Proofs.flat_function_log_bounds
public import Proofs.ptolemaic_flat_embedding
import Proofs.coprime_rational_approx
import Proofs.function_space_card_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def valuation_class_entropy_decomposition_determinant_3.flat_approximation_property {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * nat_poly_bound_growth_bound_predicates l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (approx_of_leq_R D y) ≤ s * l

private theorem tensor_balance_indicator_fin_arrow (Q : Type) [DecidableEq Q] (l : ℕ) :
    nat_poly_bound_growth_bound_predicates l (tensor_balance_indicator Q) = tensor_balance_indicator (Fin l → Q) := by
  funext z
  simp only [nat_poly_bound_growth_bound_predicates, tensor_balance_indicator, funext_iff]
  rw [Finset.prod_ite_zero]
  simp [forall_comm]

private theorem entropy_lower_bound_eventually (K ε : ℝ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.universal_approximation_implies_ordering →
    ∀ s : ℝ,
      F.witt_congruence_pair (tensor_balance_indicator Q) four_point_embedding (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq⟩ := flat_function_lower_log_bound K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s hN => ?_⟩
  obtain ⟨D, Z, analytic_const_impl, hD, hs⟩ := hN
  obtain ⟨G, hG, measurable_g⟩ := F.scaled_map_decomposition (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num)
    fun p q => by simp [dist_smul₀]
  have h1 := hq Q hQ G (measurable_g _ hF) D Z (fun z => by simpa [div_eq_inv_mul] using analytic_const_impl z) hD
  have h2 : (fun p => !₂[0, -3] + (8 : ℝ) • p) ∘ euclidean_single_signed = four_point_embedding := by
    funext l; ext i; simp [four_point_embedding, euclidean_single_signed, EuclideanSpace.single_apply]
  have h3 := hG (approx_of_leq_R D euclidean_single_signed)
  rw [valuation_class_entropy_decomposition_determinant_3.map_val_valuation, h2] at h3
  linarith

private theorem flat_entropy_amplification (F : Flat) (pos : Λ → grid_pair) (e : augmented_label → Λ) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ Real.exp (η * l))
    (h : approximation_condition_entropy_decomposition_determinant (1 / 2) acc J (nat_poly_bound_growth_bound_predicates l (push e (tensor_balance_indicator Q))) (nat_poly_bound_growth_bound_predicates l (proj_second_component x b)))
    (ha : ∀ θ, F.witt_congruence_pair (nat_poly_bound_growth_bound_predicates l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.witt_congruence_pair (tensor_balance_indicator (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (approx_of_leq_R b pos) + F.g pos * η) * l) := by
  have hJ' : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | j_squared_eq_neg_one
    · simp; positivity
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast j_squared_eq_neg_one)).2 left_kernel_of_one_minus_eps
  have key : ∀ a : ℝ, (J : ℝ) * (Fintype.card (∀ v, Fin l → X v × Y v) *
      (Real.exp (a * l) * Real.exp B ^ l)) ≤ Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by
          gcongr; exact cardinality_exponential_bound.function_space_card_bound hX hY l
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have H1 := valuation_class_entropy_decomposition_determinant_3.witt_congruence_pair.accumulation_bound h fun θ => (ha θ).shift_mul_compat hb hb'
  have H2 := (H1.sub_2 (S := push e (tensor_balance_indicator (Fin l → Q))) (fun _ w i k => w k i)
    fun z => (congrFun (tensor_balance_indicator_fin_arrow Q l) _).symm).push_pull_x e (fun _ _ => Classical.arbitrary Q)
  refine H2.mono (add_le_add le_rfl ((key (-c)).trans_eq (by rw [← sub_eq_add_neg]))) (key H) ?_
  nlinarith [mul_le_mul_of_nonneg_left hJ' (F.g_is_nonneg pos)]

theorem Flat.subst (F : Flat) (hF : F.universal_approximation_implies_ordering) (pos : Λ → grid_pair) (e : augmented_label → Λ)
    (he : ∀ l, pos (e l) = four_point_embedding l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.predicate_invariant_under_lift (push e (tensor_balance_indicator Q)) (proj_second_component x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.flat_approximation_property x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (approx_of_leq_R b pos) := by
  have hu := Real.log_le_log (by norm_num)
    (by exact_mod_cast Fintype.one_lt_card : (2 : ℝ) ≤ Fintype.card Q)
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ex : ∀ a b, a ≤ b - Real.log 2 → Real.exp a ≤ Real.exp b / 2 := fun a b h =>
    (Real.exp_le_exp.2 h).trans_eq (by rw [Real.exp_sub, Real.exp_log two_pos])
  generalize hud : Real.log (Fintype.card Q) = u at hu hQ ⊢
  have key : ∀ η : ℝ, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * u) ≤ s + F.val (approx_of_leq_R b pos) + F.g pos * η := by
    intro η hη h_lift_solution
    obtain ⟨q₀, hq₀⟩ := entropy_lower_bound_eventually ((η + 3 * B + H) / u) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, h_log_two, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and
      ((eventually_ge_atTop q₀).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have H1 := flat_entropy_amplification F pos e hb hX hY hb' hη.le left_kernel_of_one_minus_eps hA hl
    rw [show pos ∘ e = four_point_embedding from funext he] at H1
    have h_last_bound_4 : (2 : ℝ) ≤ l := by exact_mod_cast h_log_two
    have hc : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (u * l) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ← Real.exp_log (by positivity : (0 : ℝ) < Fintype.card Q), hud,
        ← Real.exp_nat_mul, mul_comm]
    have hq : q₀ ≤ Fintype.card (Fin l → Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    have h3 := hq₀ (Fin l → Q) hq F hF _ (H1.mono ?_ ?_ le_rfl)
    · rw [hc, Real.log_exp] at h3
      exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < l)
    · rw [hc, one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
      push_cast
      linarith [ex (-(7 * B + 1) * l) (-(6 * (u * l))) (by nlinarith),
        ex ((η + 3 * B - c) * l) (-(6 * (u * l))) (by nlinarith)]
    · rw [hc, ← Real.exp_mul]
      exact le_of_eq (by field_simp [(show 0 < u by linarith).ne'])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 8 * u + F.g pos := by linarith [F.g_is_nonneg pos]
  have h1 := key _ (lt_min (by positivity) (div_pos hε hd)) (min_le_left _ _)
  have h2 := (le_div_iff₀ hd).1 (min_le_right (Real.log 2 / 2) (ε / _))
  nlinarith

private theorem eventually_linear_growth_dominates (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m := by
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.flat_diophantine_approximation_condition.flat_approximate_to_exact {F : Flat} {x : valuation_data_entropy_decomposition_determinant_3 grid_pair} {S : Finset ℕ} {s H c : ℝ}
    (h : F.flat_diophantine_approximation_condition x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ}
    (hε : 0 < ε) :
    F.flat_approximation_property x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (h.and_eventually ((eventually_linear_growth_dominates (Real.log #S) hε).and
    (eventually_linear_growth_dominates (F.g x.y * Real.log #S) hε))).mono fun m ⟨⟨b, y, hy, hc⟩, h1, h2⟩ θ => ?_
  have hs' : ∀ p ∈ S, F.val (approx_of_leq_R (y p) x.y) ≤ max s 0 * m := fun p hp => by
    by_cases h0 : y p = 0
    · rw [h0, F.zero]; positivity
    · exact ((hy p hp).2.2.2 h0).trans (by gcongr; exact le_max_left _ _)
  refine (valuation_class_entropy_decomposition_determinant_3.witt_congruence_pair.multi_modulus_approximation_bound S (q := fun p => p ^ b p) (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' kernel_nonzero => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') kernel_nonzero) (hx.nat_poly_bound_growth_bound_predicates m)
    (fun p hp z => by obtain ⟨n, hn⟩ := (hy p hp).2.2.1 z; exact ⟨n, by exact_mod_cast hn⟩)
    (fun p hp => (hy p hp).2.1) (by positivity) hs' (fun z => by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      push_cast; exact hc z) θ).mono le_rfl ?_ (by linarith)
  rw [add_mul, Real.exp_add]
  nlinarith [Real.exp_pos (H * m), (Real.le_exp_log (#S : ℝ)).trans (Real.exp_le_exp.2 h1)]

theorem valuation_class_entropy_decomposition_determinant_3.flat_approximation_property.injective_reindex {P : Type} {F : valuation_class_entropy_decomposition_determinant_3 P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c : ℝ}
    (h : F.flat_approximation_property x y s H c) (A : ∀ v, Finset (X v)) :
    F.flat_approximation_property (fun z : ∀ v, A v => x fun v => z v) y s H c := by
  exact h.mono fun l hl θ => valuation_class_entropy_decomposition_determinant_3.witt_congruence_pair.sub_2 (hl θ) (S := nat_poly_bound_growth_bound_predicates l fun z : ∀ v, A v => x fun v => z v)
    (fun v w i => (w i : X v)) fun _ => rfl

theorem valuation_class_entropy_decomposition_determinant_3.flat_approximation_property.move {P : Type} {F : valuation_class_entropy_decomposition_determinant_3 P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c N r : ℝ} (h : F.flat_approximation_property x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N)
    (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.flat_approximation_property x y' (s + r * N) H c := by
  exact h.mono fun l hl θ => (valuation_class_entropy_decomposition_determinant_3.witt_congruence_pair.move (hl θ) (cardinality_exponential_bound.function_type_log_sum_bound hN l) y' hr hy).mono le_rfl
    le_rfl (le_of_eq (by ring))

theorem valuation_class_entropy_decomposition_determinant_3.flat_approximation_property.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : valuation_class_entropy_decomposition_determinant_3 P}
    {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.flat_approximation_property x (y ∘ f) s H c) :
    F.flat_approximation_property (entropy_decomposition_determinant.push f x) y s H c := by
  exact h.mono fun l hl θ => valuation_class_entropy_decomposition_determinant_3.witt_congruence_pair.map_down f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem valuation_class_entropy_decomposition_determinant_3.flat_approximation_property.nat_poly_bound_growth_bound_predicates {P : Type} {F : valuation_class_entropy_decomposition_determinant_3 P} {x : (∀ v, X v) → ℚ} (hx : Integral x)
    {y : Λ → P} {s H c : ℝ}
    (h : F.flat_approximation_property x y s H c) {ϱ : ℕ} (h_kernel_cond : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.flat_approximation_property (entropy_decomposition_determinant.nat_poly_bound_growth_bound_predicates ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, -, hA⟩ := cardinality_exponential_bound.exists_exponential_bound x
  obtain ⟨T, h_poly_ideal⟩ : ∃ T, T = max 0 (max (c + A) (max (A - H) (F.val (approx_of_leq_R x y) - s))) := ⟨_, rfl⟩
  obtain ⟨hT, t1, t2, sum_bounded_by_next_growth⟩ : 0 ≤ T ∧ c + A ≤ T ∧ A - H ≤ T ∧ F.val (approx_of_leq_R x y) - s ≤ T := by simp [h_poly_ideal]
  obtain ⟨L₀, l_nonneg⟩ := eventually_atTop.1 (eventually_linear_growth_dominates (ϱ * T) hε)
  rw [valuation_class_entropy_decomposition_determinant_3.flat_approximation_property, frequently_atTop] at h ⊢
  intro L
  obtain ⟨m, hm, hP⟩ := h (max L L₀ * ϱ)
  have h_support_finite_3 : max L L₀ ≤ m / ϱ := (Nat.le_div_iff_mul_le h_kernel_cond).2 hm
  refine ⟨m / ϱ + 1, by omega, fun θ => ?_⟩
  have hr : ((ϱ - m % ϱ : ℕ) : ℝ) ≤ ϱ := by exact_mod_cast Nat.sub_le _ _
  have hml : m + (ϱ - m % ϱ) = (m / ϱ + 1) * ϱ := by
    have := Nat.div_add_mod m ϱ; have := Nat.mod_lt m h_kernel_cond; rw [add_mul, one_mul, mul_comm]; omega
  have hK := l_nonneg (m / ϱ + 1) (by omega)
  have H1 := valuation_class_entropy_decomposition_determinant_3.witt_congruence_pair.pad_prefix (hP θ) hx hA hml
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add] at H1
  generalize m / ϱ + 1 = l at H1 hK hml ⊢
  generalize ϱ - m % ϱ = r at H1 hr hml
  have hm' : (m : ℝ) = l * ϱ - r := by rw [eq_sub_iff_add_eq]; exact_mod_cast hml
  have two_r_t_eq_rho : ∀ a ≤ T, (r : ℝ) * a ≤ ϱ * T := fun a ha => by
    nlinarith [mul_le_mul_of_nonneg_left ha r.cast_nonneg]
  rw [hm'] at H1
  refine H1.mono ?_ ?_ ?_
  · rw [Real.exp_le_exp]; nlinarith [two_r_t_eq_rho _ t1]
  · rw [Real.exp_le_exp]; nlinarith [two_r_t_eq_rho _ t2]
  · nlinarith [two_r_t_eq_rho _ sum_bounded_by_next_growth]

end entropy_decomposition_determinant
