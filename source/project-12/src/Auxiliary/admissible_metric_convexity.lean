module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope

@[expose] public section

namespace place_type_measure_minkowski_constructions.M
open Filter Topology Set

def lattice_integral_closure {Y : Type} (d : Y → Y → ℝ) (x y : Y) (r : ℝ) (c : Y) : Prop :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

structure admissible_metric_class (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  triangular_map : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b => d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b => s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i => e i a b) F (𝓝 (d a b))) → S Y d
  weyl_element : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, lattice_integral_closure d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : admissible_metric_class S) {Y : Type} {d : Y → Y → ℝ}
include I

lemma admissible_metric_class.cross_pair_norm (h : S Y d) (x y) : 0 ≤ d x y := by
  linarith [I.triangular_map h x y x, I.comm h x y, I.self h x]

lemma admissible_metric_class.between_points_inequality (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') : 2 * d b e ≤ d b' e + d b e' := by
  wlog hw : d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    linarith [I.comm h e' b, I.comm h e b', I.comm h b e]
  have t1 := I.triangular_map h b b' e; have t2 := I.triangular_map h b e e'
  rcases (I.cross_pair_norm h b b').eq_or_lt with h0 | h0
  · linarith
  obtain ⟨K, hK⟩ := I.weyl_element h a c b b' e e'
  rw [h1, h2, ← h3] at hK
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (d b e' - d b' e) / (2 * d b b') := ⟨_, rfl⟩
  have theta_nonvanishing_teichmuller_lift_congruence : 0 ≤ θ := hθ ▸ div_nonneg (by linarith) (by linarith)
  have h_lift_indep : θ ≤ 1 := hθ ▸ (div_le_one (by linarith)).2 (by linarith)
  have lift_component : θ * (2 * d b b') = d b e' - d b' e := by rw [hθ]; field_simp
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K + 2 * d b b') / (2 * d b e - (d b' e + d b e')))
  rw [div_lt_iff₀ (by linarith)] at hm
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨l, hl⟩ := hK m ⌊θ * m⌋₊ (Nat.floor_le_of_le (by nlinarith))
  have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg theta_nonvanishing_teichmuller_lift_congruence m0)) h0.le
  have f2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (θ * m)).le h0.le
  have parametric_hypotheses_imply_cardinality_bound := congrArg (· * (m:ℝ)) lift_component
  rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl) with k | k <;> nlinarith

lemma admissible_metric_class.floor_div_unique (h : S Y d) {x y r c c'} (h1 : lattice_integral_closure d x y r c) (h2 : lattice_integral_closure d x y r c') : d c c' = 0 := by
  obtain ⟨Z, e, i, m, morphism_evaluation_at_points, hi, m1, max_val_second_pair, -⟩ := I.sat h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) * d x y := ⟨_, rfl⟩
  have key : ∀ M : ℕ, 0 < M → d c c' ^ 2 ≤ (ρ / M) ^ 2 * (2 * M) := by
    intro M hM
    have M0 : (0:ℝ) < M := by exact_mod_cast hM
    have bounded_integrality_implies_subring : ∀ j : ℕ, j ≤ M → (j:ℝ) / M ∈ Icc (0:ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one M0).2 (by exact_mod_cast hj)⟩
    have A : ∀ c, lattice_integral_closure d x y r c → ∀ j : ℕ, j ≤ M → e (i y) (m y c (j / M)) = j * (ρ / M) ∧
        e (m y c (j / M)) (i c) = ρ - j * (ρ / M) := fun c hc j hj => by
      have := m1 y c _ (bounded_integrality_implies_subring j hj)
      rw [lattice_integral_closure, hi, I.comm h y c, hc.2, ← hρ] at this
      exact ⟨by rw [this.1]; ring, by rw [this.2]; ring⟩
    have B : ∀ c, lattice_integral_closure d x y r c → ∀ j : ℕ, j + 1 ≤ M →
        e (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) = ρ / M ∧
        e (i x) (m y c ((j + 1 : ℕ) / M)) + e (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) +
          e (m y c (j / M)) (i y) = e (i x) (i y) := fun c hc j hj => by
      have a1 := A c hc j (by omega); have a2 := A c hc _ hj
      have a3 := max_val_second_pair y c _ (bounded_integrality_implies_subring _ hj) _ (bounded_integrality_implies_subring j (by omega))
      rw [I.comm h y c, hc.2, ← hρ, show ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M by push_cast; ring,
        abs_of_pos (by positivity), one_div_mul_eq_div] at a3
      generalize m y c ((j + 1 : ℕ) / M) = u at *
      generalize m y c (j / M) = v at *
      have := I.triangular_map morphism_evaluation_at_points (i y) v u; have := I.comm morphism_evaluation_at_points u v; have := I.triangular_map morphism_evaluation_at_points (i x) (i c) u
      have := I.comm morphism_evaluation_at_points u (i c); have := I.comm morphism_evaluation_at_points v (i y); have := I.triangular_map morphism_evaluation_at_points (i x) u (i y)
      have := I.comm morphism_evaluation_at_points u (i y); have := hi x c; have := hi x y; have := hc.1
      push_cast at a2
      constructor <;> linarith
    have C : ∀ n a b : ℕ, a + b = n → a ≤ M → b ≤ M →
        e (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ (ρ / M) ^ 2 * ((a - b) ^ 2 + a + b) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro a b hn ha hb
      have n0 := I.cross_pair_norm morphism_evaluation_at_points (m y c (a / M)) (m y c' (b / M))
      have t := I.triangular_map morphism_evaluation_at_points (m y c (a / M)) (i y) (m y c' (b / M))
      rw [I.comm morphism_evaluation_at_points _ (i y), (A c h1 a ha).1, (A c' h2 b hb).1] at t
      have t := pow_le_pow_left₀ n0 t 2
      rcases a with _ | a
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ / M)) (Nat.cast_nonneg (α := ℝ) b)]
      rcases b with _ | b
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ / M)) (Nat.cast_nonneg (α := ℝ) (a + 1))]
      have w := I.between_points_inequality morphism_evaluation_at_points (B c h1 a ha).2 (B c' h2 b hb).2 ((B c h1 a ha).1.trans (B c' h2 b hb).1.symm)
      have choice_I2_lower_bound := ih _ (by omega) a (b + 1) rfl (by omega) hb
      have choice_alpha_exponential_bound := ih _ (by omega) (a + 1) b rfl ha (by omega)
      have w := pow_le_pow_left₀ (by linarith) w 2
      generalize e (m y c ((a + 1 : ℕ) / M)) (m y c' ((b + 1 : ℕ) / M)) = f at *
      generalize e (m y c (a / M)) (m y c' ((b + 1 : ℕ) / M)) = f1 at *
      generalize e (m y c ((a + 1 : ℕ) / M)) (m y c' (b / M)) = f2 at *
      push_cast at *
      nlinarith [sq_nonneg (f1 - f2)]
    have c1 := C _ M M rfl le_rfl le_rfl
    have a1 := (A c h1 M le_rfl).2; have a2 := (A c' h2 M le_rfl).2
    rw [mul_div_cancel₀ _ M0.ne'] at a1 a2
    refine (pow_le_pow_left₀ (I.cross_pair_norm h _ _) ?_ 2).trans (c1.trans_eq (by ring))
    generalize m y c (M / M) = u at *
    generalize m y c' (M / M) = v at *
    linarith [hi c c', I.triangular_map morphism_evaluation_at_points (i c) u (i c'), I.triangular_map morphism_evaluation_at_points u v (i c'), I.comm morphism_evaluation_at_points u (i c)]
  by_contra hc
  have p : 0 < d c c' ^ 2 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 / d c c' ^ 2)
  have M0 : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have := key M (by exact_mod_cast M0)
  rw [show (ρ / M) ^ 2 * (2 * M) = 2 * ρ ^ 2 / M by field_simp, le_div_iff₀ M0] at this
  rw [div_lt_iff₀ p] at hM
  linarith

lemma admissible_metric_class.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : lattice_integral_closure d x y r c)
    (h2 : lattice_integral_closure d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  obtain ⟨Z, e, i, m, morphism_evaluation_at_points, hi, m1, -, implication_chain_2⟩ := I.sat h
  have a1 := I.floor_div_unique morphism_evaluation_at_points (c := i c) (by simpa only [lattice_integral_closure, hi] using h1) (m1 x y r hr)
  have a2 := I.floor_div_unique morphism_evaluation_at_points (c' := i c') (m1 x' y' r hr) (by simpa only [lattice_integral_closure, hi] using h2)
  linarith [hi c c', I.triangular_map morphism_evaluation_at_points (i c) (m x y r) (i c'), I.triangular_map morphism_evaluation_at_points (m x y r) (m x' y' r) (i c'), implication_chain_2 x y x' y' r hr]

lemma admissible_metric_class.midpoint_existence (h : S Y d) (x r) : lattice_integral_closure d x x r x := by simp [lattice_integral_closure, I.self h]

omit I in
lemma ultrafilter_limit_ennreal {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  have : ∀ t, ∃ g, Tendsto (fun i => f i t) U (𝓝 g) := fun t => by
    obtain ⟨C, hC⟩ := h t
    obtain ⟨g, -, hg⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun i => f i t)
      (le_principal_iff.2 (hC.mono fun i hi => abs_le.1 hi))
    exact ⟨g, hg⟩
  exact Classical.axiomOfChoice this

end place_type_measure_minkowski_constructions.M

namespace place_type_measure_minkowski_constructions.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : admissible_metric_class S) {Y : Type} {d : Y → Y → ℝ}

def main_structure_unitary_approximation_setup (d : Y → Y → ℝ) (γ : ℝ → Y) : Prop := ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
def realizes_L (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) : Prop :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ main_structure_unitary_approximation_setup d γ ∧ ∀ s, L s = d (γ s) A
def solution_structure_valuation_derivation_core (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) : Prop :=
  S (ℝ × ℝ) (fun u v => N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma main_structure_unitary_approximation_setup.log_level_div {γ} (h : main_structure_unitary_approximation_setup d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : lattice_integral_closure d (γ s) (γ t) r (γ u) := by
  have : u ∈ Icc (-1:ℝ) 2 := hu ▸ convex_Icc _ _ hs ht (sub_nonneg.2 hr.2) hr.1 (by ring)
  rw [lattice_integral_closure, h _ hs _ this, h _ this _ ht, h _ hs _ ht, show s - u = r * (s - t) by rw [hu]; ring,
    show u - t = (1 - r) * (s - t) by rw [hu]; ring, abs_mul, abs_mul, abs_of_nonneg hr.1,
    abs_of_nonneg (sub_nonneg.2 hr.2)]
  exact ⟨rfl, rfl⟩
include I

lemma realizes_L.realized_L_lipschitz {L} (h : realizes_L S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) : L s ≤ L t + |s - t| := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  rw [hL, hL, ← g s hs t ht, add_comm]; exact I.triangular_map h ..
lemma realizes_L.realized_L_convex {L} (h : realizes_L S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  simp only [hL]
  exact I.conv h ⟨hb, by linarith⟩ (g.log_level_div hs ht ⟨hb, by linarith⟩ rfl) (I.midpoint_existence h A b)

lemma realizes_L.realized_L_right_derivative {L} (h : realizes_L S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have k := MonotoneOn.tendsto_nhdsWithin_Ioo_right (f := fun x => (L x - L 0) / (x - 0)) (x := 0) (y := 2)
    ⟨1, by norm_num⟩ (fun x hx y hy hxy => (h.realized_L_convex I).secant_mono z ⟨by linarith [hx.1], hx.2.le⟩
      ⟨by linarith [hy.1], hy.2.le⟩ hx.1.ne' hy.1.ne' hxy) ⟨-1, by
      rintro _ ⟨x, hx, rfl⟩
      have := h.realized_L_lipschitz I z (t := x) ⟨by linarith [hx.1], hx.2.le⟩
      rw [zero_sub, abs_neg, abs_of_pos hx.1] at this
      beta_reduce; rw [sub_zero, le_div_iff₀ hx.1]; linarith⟩
  generalize sInf (_ : Set ℝ) = β at k
  refine ⟨β, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have : Tendsto (fun e : ℝ => e * s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_id.mul_const s).mono_left (nhdsWithin_le_nhds (a := (0:ℝ))),
      eventually_mem_nhdsWithin.mono fun e he => mul_pos he hs⟩
  refine ((k.comp this).mul_const s).congr fun e => ?_
  simp only [Function.comp, sub_zero]
  rw [← div_div, div_mul_cancel₀ _ hs.ne']

lemma admissible_metric_class.iterative_geodesic_extension (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop), S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ lattice_integral_closure e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, by simp⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨Z', e', j, m, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, -⟩ := I.sat h1
    refine ⟨Z', e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, product_le_c_m_sq_both_le_m, fun u v => (product_le_c_m_sq_one_le_cm ..).trans (h2 ..),
      fun k x _ => ⟨_, h3 k x, rfl⟩, fun k z hz hk => (hz (by omega)).imp fun x hx => ⟨h4 _ _ hx.1, hx.2⟩,
      fun k hk x y r hx hy hr => ?_⟩
    obtain ⟨x, hx', rfl⟩ := hx (by omega)
    obtain ⟨y, hy', rfl⟩ := hy (by omega)
    by_cases hk : k < n
    · obtain ⟨c, c1, c2⟩ := h5 k hk x y r hx' hy' hr
      exact ⟨j c, fun _ => ⟨c, c1, rfl⟩, by simpa only [lattice_integral_closure, product_le_c_m_sq_one_le_cm] using c2⟩
    · exact ⟨_, fun _ => by omega, product_le_c_m_sq_one_le_cm_sym x y r hr⟩

def bounded_by_m (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) : Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma bounded_by_m.of_fintype_sum (h : S Y d) {o z z'} (hz : bounded_by_m d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : bounded_by_m d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C + (c + 1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin] with e a b c d
  nlinarith [I.triangular_map h o (z e) (z' e), mul_le_mul_of_nonneg_left c.le (le_of_lt d)]

lemma admissible_metric_class.span_set (h : S Y d) (o : Y) : ∃ w : {z // bounded_by_m d o z} → {z // bounded_by_m d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) → w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := ultrafilter_limit_ennreal U (fun e (t : {z // bounded_by_m d o z} × {z // bounded_by_m d o z}) => d (t.1.1 e) (t.2.1 e) / e) fun t => by
    obtain ⟨C, hC⟩ := t.1.2; obtain ⟨C', hC'⟩ := t.2.2
    refine ⟨C + C', Eventually.filter_mono hU ?_⟩
    filter_upwards [hC, hC', self_mem_nhdsWithin] with e a b c
    rw [abs_of_nonneg (div_nonneg (I.cross_pair_norm h ..) (le_of_lt c)), div_le_iff₀ c]
    linarith [I.triangular_map h (t.1.1 e) o (t.2.1 e), I.comm h o (t.1.1 e)]
  refine ⟨fun a b => w (a, b), I.lim U (fun e a b => (if 0 < e then e⁻¹ else 1) * d (a.1 e) (b.1 e))
    (fun e => I.scale (I.pull h fun a : {z // bounded_by_m d o z} => a.1 e) _ (by split_ifs <;> positivity))
    fun a b => (hw (a, b)).congr' (Eventually.filter_mono hU ?_), fun z z' g c hg H => ?_, fun z z' g c hg H => ?_,
    fun z z' y y' H => ⟨?_, fun r H => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [if_pos (show 0 < e from he), div_eq_inv_mul]
  · refine le_of_tendsto_of_tendsto (hw _) (hg.mono_left hU) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (div_le_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hg.mono_left hU) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (le_div_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hw _) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact div_le_div_of_nonneg_right a (le_of_lt b)
  · refine tendsto_nhds_unique_of_eventuallyEq (hw _) ((hw _).const_mul r) (Eventually.filter_mono hU ?_)
    filter_upwards [H] with e a
    rw [a, mul_div_assoc]

lemma realizes_L.product_upper_set {L} (hL : realizes_L S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, lattice_integral_closure w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := hL.realized_L_right_derivative I
  have realized_L_lipschitz := fun s t => hL.realized_L_lipschitz I (s := s) (t := t)
  obtain ⟨covering_property_fast_growing_bounds_algebraic, d0, e_two_arg_function, h_gamma_nonneg, h0, permuted_u_nonzero, hL⟩ := hL
  obtain ⟨Y, d, i, P, h, hi, p1, p2, two_pow_le_ack_three⟩ := I.iterative_geodesic_extension h0 3
  obtain ⟨γ, A, g, hL, h_gamma_sub_delta, analytic_apply_shift⟩ : ∃ (γ : ℝ → Y) (A : Y), main_structure_unitary_approximation_setup d γ ∧ (∀ s, d (γ s) A = L s) ∧ (∀ s, P 0 (γ s)) ∧ ∀ k, P k A :=
    ⟨i ∘ h_gamma_nonneg, i e_two_arg_function, fun s hs t ht => (hi ..).trans (permuted_u_nonzero s hs t ht), fun s => (hi ..).trans (hL s).symm,
      fun _ => p1 .., fun _ => p1 ..⟩
  have : Nonempty Y := ⟨A⟩
  choose! m m1 max_val_second_pair using two_pow_le_ack_three
  obtain ⟨w, hw, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3⟩ := I.span_set h (γ 0)
  have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have char_coeff_map_range : ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), e * s ∈ Icc (0:ℝ) 1 := fun s hs => by
    filter_upwards [(t0.mul_const s).eventually (gt_mem_nhds (by simp : 0 * s < 1)), self_mem_nhdsWithin] with e a b
    exact ⟨mul_nonneg (le_of_lt b) hs, a.le⟩
  have valuation_sub_le_valuation_derivation_core : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → x ∈ Icc (-1:ℝ) 2 := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have h_convex_comb_2 : ∀ s, 0 ≤ s → Tendsto (fun e => L (e * s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := (t0.mul (hβ s hs)).add_const (L 0)
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [mul_div_cancel₀ _ (ne_of_gt he)]; ring
  have full_witness_property : ∀ s, 0 ≤ s → bounded_by_m d (γ 0) fun e => γ (e * s) := fun s hs => ⟨s, (char_coeff_map_range s hs).mono fun e he => by
    rw [g _ (by norm_num) _ (valuation_sub_le_valuation_derivation_core he), zero_sub, abs_neg, abs_of_nonneg he.1]⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → {z // bounded_by_m d (γ 0) z}, ∀ x, 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 ((G x).1 e) ∧ lattice_integral_closure d (γ (e * x.1)) A (e * x.2) ((G x).1 e) := by
    refine Classical.axiomOfChoice (r := fun (x : ℝ × ℝ) (z : {z // bounded_by_m d (γ 0) z}) => 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 (z.1 e) ∧ lattice_integral_closure d (γ (e * x.1)) A (e * x.2) (z.1 e)) fun x => ?_
    by_cases hx : 0 ≤ x
    · have k := (char_coeff_map_range x.2 hx.2).mono fun e he => And.intro (m1 0 (by omega) _ _ _ (h_gamma_sub_delta (e * x.1)) (analytic_apply_shift 0) he)
        (max_val_second_pair 0 (by omega) _ _ _ (h_gamma_sub_delta (e * x.1)) (analytic_apply_shift 0) he)
      exact ⟨⟨_, (full_witness_property x.1 hx.1).of_fintype_sum I h ((h_convex_comb_2 x.1 hx.1).const_mul x.2) (k.mono fun e he => by
        rw [he.2.1, hL, mul_assoc])⟩, fun _ => k⟩
    · exact ⟨⟨_, full_witness_property 0 le_rfl⟩, fun h => absurd h hx⟩
  have mid : ∀ s t (hs : 0 ≤ s), 0 ≤ t → ∀ (z : {z // bounded_by_m d (γ 0) z}) (g1 g2 : ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t * L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t * L 0)) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), P 2 (z.1 e) ∧ d (γ (e * s)) (z.1 e) ≤ e * g1 e ∧ d (z.1 e) A ≤ L (e * s) - e * g2 e) →
      ∃ y, lattice_integral_closure w ⟨_, full_witness_property s hs⟩ y (1 / 2) z ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), lattice_integral_closure d (z.1 e) A (e * t) (y.1 e) := by
    intro s t hs ht z g1 g2 a1 a2 H
    have k := (H.and (char_coeff_map_range t ht)).mono fun e he => max_val_second_pair 2 (by omega) _ _ _ he.1.1 (analytic_apply_shift 2) he.2
    have product_le_c_m_sq_both_le_m := ((h_convex_comb_2 s hs).sub (t0.mul a2)).const_mul t
    have product_le_c_m_sq_one_le_cm : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (m 2 (z.1 e) A (e * t)) ≤ e * (t * (L (e * s) - e * g2 e)) := by
      filter_upwards [k, H, char_coeff_map_range t ht] with e a b c
      rw [a.1, ← mul_assoc]; exact mul_le_mul_of_nonneg_left b.2.2 c.1
    refine ⟨⟨_, z.2.of_fintype_sum I h product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm⟩, ?_, k⟩
    have g23_has_valuation_one := period_matrix_col0 ⟨_, full_witness_property s hs⟩ z _ _ a1 (H.mono fun _ h => h.2.1)
    have product_le_exponential := period_matrix_col0 z ⟨_, z.2.of_fintype_sum I h product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm⟩ _ _ product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm
    have card_le_two_pow_threshold := between_points_inequality ⟨_, full_witness_property s hs⟩ ⟨_, z.2.of_fintype_sum I h product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm⟩ _ _ (((h_convex_comb_2 s hs).const_mul t).add
      (((t0.mul_const t).const_sub 1).mul a2)) (by
      filter_upwards [k, H, char_coeff_map_range t ht] with e a b c
      have := I.triangular_map h (γ (e * s)) (m 2 (z.1 e) A (e * t)) A
      rw [a.2, hL] at this
      nlinarith [mul_le_mul_of_nonneg_left b.2.2 (sub_nonneg.2 c.2)])
    have complex_expression_le_bound := I.triangular_map hw ⟨_, full_witness_property s hs⟩ z ⟨_, z.2.of_fintype_sum I h product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm⟩
    constructor <;> linarith
  have permuted_u_nonzero : ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e * s)) ((G (s, 0)).1 e) = 0 := fun s hs =>
    (hG (s, 0) ⟨hs, le_rfl⟩).mono fun e he => by simpa using he.2.1
  have normalized_variable_ratio : ∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, lattice_integral_closure w (G x) (G y) r (G ((1 - r) • x + r • y)) := by
    intro x y hx hy r hr
    obtain ⟨v, boolean_component_weight⟩ : ∃ v, v = (1 - r) • x + r • y := ⟨_, rfl⟩
    have v0 : 0 ≤ v := boolean_component_weight ▸ ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.1) (mul_nonneg hr.1 hy.1),
      add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.2) (mul_nonneg hr.1 hy.2)⟩
    have v1 : v.1 = (1 - r) * x.1 + r * y.1 := by simp [boolean_component_weight]
    have v2 : v.2 = (1 - r) * x.2 + r * y.2 := by simp [boolean_component_weight]
    rw [← boolean_component_weight]
    have k := ((hG x hx).and (hG y hy)).mono fun e he => And.intro (m1 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
      (max_val_second_pair 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
    have product_le_c_m_sq_both_le_m := (((h_convex_comb_2 _ hx.1).const_mul x.2).const_mul (1 - r)).add (((h_convex_comb_2 _ hy.1).const_mul y.2).const_mul r)
    rw [show (1 - r) * (x.2 * L 0) + r * (y.2 * L 0) = v.2 * L 0 by rw [v2]; ring] at product_le_c_m_sq_both_le_m
    have product_le_c_m_sq_one_le_cm : ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e * v.1)) (m 1 ((G x).1 e) ((G y).1 e) r) ≤
        e * ((1 - r) * (x.2 * L (e * x.1)) + r * (y.2 * L (e * y.1))) := by
      filter_upwards [k, hG x hx, hG y hy, char_coeff_map_range _ hx.1, char_coeff_map_range _ hy.1] with e a b c b' c'
      refine (I.conv h hr (g.log_level_div (valuation_sub_le_valuation_derivation_core b') (valuation_sub_le_valuation_derivation_core c') hr (by rw [v1]; ring)) a.2).trans_eq ?_
      rw [b.2.1, c.2.1, hL, hL]; ring
    have product_le_c_m_sq_one_le_cm_sym := product_le_c_m_sq_both_le_m.add ((hβ _ v0.1).sub (((hβ _ hx.1).const_mul (1 - r)).add ((hβ _ hy.1).const_mul r)))
    rw [show v.2 * L 0 + (β * v.1 - ((1 - r) * (β * x.1) + r * (β * y.1))) = v.2 * L 0 by rw [v1]; ring] at product_le_c_m_sq_one_le_cm_sym
    obtain ⟨u, hu⟩ : ∃ u : {z // bounded_by_m d (γ 0) z}, ∀ e, m 1 ((G x).1 e) ((G y).1 e) r = u.1 e :=
      ⟨⟨_, (full_witness_property _ v0.1).of_fintype_sum I h product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm⟩, fun _ => rfl⟩
    simp only [hu] at k product_le_c_m_sq_one_le_cm
    obtain ⟨parameter_y_at_least_one, a1, a2⟩ := mid _ _ v0.1 v0.2 u _ _ product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm_sym (by
      filter_upwards [k, product_le_c_m_sq_one_le_cm, hG x hx, hG y hy, self_mem_nhdsWithin] with e a a' b c e0
      refine ⟨a.1, a', (I.conv h hr a.2 (I.midpoint_existence h A r)).trans_eq ?_⟩
      have : e ≠ 0 := ne_of_gt e0
      rw [b.2.2, c.2.2, hL, hL]; field_simp; ring)
    obtain ⟨y2, g23_has_valuation_one, product_le_exponential⟩ := mid _ _ v0.1 v0.2 (G v) _ _ ((h_convex_comb_2 _ v0.1).const_mul v.2) ((h_convex_comb_2 _ v0.1).const_mul v.2)
      ((hG v v0).mono fun e he => ⟨p2 _ _ he.1, by rw [he.2.1, hL, mul_assoc], by rw [he.2.2, hL]; linarith⟩)
    have c1 := I.conv hw (by norm_num) a1 g23_has_valuation_one
    have c2 := (weight_vector_root_height_bounds_3_3 parameter_y_at_least_one y2 u (G v) (by
      filter_upwards [a2, product_le_exponential, char_coeff_map_range _ v0.2] with e a b c
      have := I.conv h c a b
      rw [I.self h] at this
      nlinarith [mul_nonneg c.1 (I.cross_pair_norm h (u.1 e) ((G v).1 e))])).1
    rw [I.self hw] at c1
    have matrix_divisibility_implies_subspace_preservation := (weight_vector_root_height_bounds_3_3 (G x) u (G x) (G y) (k.mono fun e he => he.2.1.trans_le
      (mul_le_of_le_one_left (I.cross_pair_norm h ..) hr.2))).2 _ (k.mono fun e he => he.2.1)
    have four_element_fin_vector := (weight_vector_root_height_bounds_3_3 u (G y) (G x) (G y) (k.mono fun e he => he.2.2.trans_le
      (mul_le_of_le_one_left (I.cross_pair_norm h ..) (by linarith [hr.1])))).2 _ (k.mono fun e he => he.2.2)
    have := I.triangular_map hw (G x) u (G v); have := I.triangular_map hw (G v) u (G y); have := I.comm hw u (G v)
    have := I.triangular_map hw (G x) (G v) (G y)
    constructor <;> linarith
  have monomial_real_component : ∀ s t, 0 ≤ s → 0 ≤ t → w (G (s, 0)) (G (s, t)) = t * L 0 := fun s t hs ht => by
    have k : ∀ᶠ e in 𝓝[>] (0:ℝ), d ((G (s, 0)).1 e) ((G (s, t)).1 e) = e * (t * L (e * s)) := by
      filter_upwards [permuted_u_nonzero s hs, hG (s, t) ⟨hs, ht⟩] with e a b
      have := b.2.1
      rw [hL] at this
      linarith [I.triangular_map h ((G (s, 0)).1 e) (γ (e * s)) ((G (s, t)).1 e), I.comm h (γ (e * s)) ((G (s, 0)).1 e),
        I.triangular_map h (γ (e * s)) ((G (s, 0)).1 e) ((G (s, t)).1 e)]
    exact le_antisymm (period_matrix_col0 _ _ _ _ ((h_convex_comb_2 s hs).const_mul t) (k.mono fun _ => le_of_eq))
      (between_points_inequality _ _ _ _ ((h_convex_comb_2 s hs).const_mul t) (k.mono fun _ => ge_of_eq))
  refine ⟨_, I.pull hw G, normalized_variable_ratio, fun s t t' hs ht ht' => ?_, fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_,
    fun a ha => ?_⟩
  · rcases ht'.eq_or_lt with rfl | k
    · simp [I.self hw]
    have p : 0 < t' := by linarith
    have := (normalized_variable_ratio (s, 0) (s, t') ⟨hs, le_rfl⟩ ⟨hs, p.le⟩ (t / t') ⟨by positivity, (div_le_one p).2 ht'⟩).2
    rw [monomial_real_component s t' hs p.le, show (1 - t / t') • (s, (0:ℝ)) + (t / t') • (s, t') = (s, t) by
      ext <;> simp [p.ne']; ring] at this
    rw [this]; field_simp
  · refine period_matrix_col0 _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [hG (s, t) ⟨hs, ht⟩, hG (s', t) ⟨hs', ht⟩, char_coeff_map_range s hs, char_coeff_map_range s' hs', char_coeff_map_range t ht, self_mem_nhdsWithin]
      with e a b c c' k e0
    have := I.conv h k a.2 b.2
    rw [I.self h, g _ (valuation_sub_le_valuation_derivation_core c) _ (valuation_sub_le_valuation_derivation_core c'), ← mul_sub, abs_mul, abs_of_pos e0] at this
    nlinarith [mul_nonneg k.1 (mul_nonneg (le_of_lt e0) (abs_nonneg (s - s')))]
  · refine between_points_inequality _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [permuted_u_nonzero s hs, permuted_u_nonzero s' hs', char_coeff_map_range s hs, char_coeff_map_range s' hs', self_mem_nhdsWithin] with e a b c c' e0
    have := g _ (valuation_sub_le_valuation_derivation_core c) _ (valuation_sub_le_valuation_derivation_core c')
    rw [← mul_sub, abs_mul, abs_of_pos e0] at this
    linarith [I.triangular_map h (γ (e * s)) ((G (s, 0)).1 e) (γ (e * s')), I.comm h (γ (e * s')) ((G (s', 0)).1 e),
      I.triangular_map h ((G (s, 0)).1 e) ((G (s', 0)).1 e) (γ (e * s'))]
  · refine period_matrix_col0 _ _ _ _ (by simpa using t0.const_add (L a)) ?_
    filter_upwards [permuted_u_nonzero (1 + a) (by linarith [ha.1]), hG (1, 1) ⟨zero_le_one, zero_le_one⟩, char_coeff_map_range 1 zero_le_one,
      t0.eventually (gt_mem_nhds (sub_pos.2 ha.2))] with e a1 b c k
    simp only [mul_one] at b c
    have m : e + a ∈ Icc (-1:ℝ) 2 := ⟨by linarith [c.1, ha.1], by linarith⟩
    have product_le_c_m_sq_both_le_m := I.conv h c (g.log_level_div (u := e * (1 + a)) (valuation_sub_le_valuation_derivation_core c) m c (by ring)) b.2
    have product_le_c_m_sq_one_le_cm := realized_L_lipschitz _ _ m ⟨ha.1, ha.2.le⟩
    rw [add_sub_cancel_right, abs_of_nonneg c.1] at product_le_c_m_sq_one_le_cm
    rw [I.self h, hL] at product_le_c_m_sq_both_le_m
    linarith [I.triangular_map h ((G (1 + a, 0)).1 e) (γ (e * (1 + a))) ((G (1, 1)).1 e),
      I.comm h (γ (e * (1 + a))) ((G (1 + a, 0)).1 e), mul_le_mul_of_nonneg_left product_le_c_m_sq_one_le_cm c.1]

lemma realizes_L.flat {L} (hL : realizes_L S L) : ∃ N, solution_structure_valuation_derivation_core S N ∧ N (0, -1) = L 0 ∧ ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, h, normalized_variable_ratio, monomial_real_component, neg_low_s, derivation_vanishes_on_solutions, top⟩ := hL.product_upper_set I
  have build_step_result : ∀ x y, 0 ≤ x → 0 ≤ y → w x y ≤ |x.1 - y.1| + |x.2 - y.2| * L 0 := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hx hy
    refine (I.triangular_map h _ (s', t) _).trans (add_le_add (neg_low_s _ _ _ hx.1 hy.1 hx.2) (le_of_eq ?_))
    rcases le_total t t' with k | k
    · rw [monomial_real_component _ _ _ hy.1 hx.2 k, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]
    · rw [I.comm h, monomial_real_component _ _ _ hy.1 hy.2 k, abs_of_nonneg (sub_nonneg.2 k)]
  have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have char_coeff_map_range : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ∈ Icc (0:ℝ) 1 := by
    filter_upwards [t0.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with e a b
    exact ⟨b, le_of_lt b, a.le⟩
  have tail_span : ∀ x z : ℝ × ℝ, 0 ≤ x → 0 ≤ z → ∀ r : ℝ, 0 < r ∧ r ∈ Icc (0:ℝ) 1 →
      0 ≤ x + r⁻¹ • z ∧ lattice_integral_closure w x (x + r⁻¹ • z) r (x + z) := fun x z hx hz r hr => by
    have k : 0 ≤ x + r⁻¹ • z := ⟨add_nonneg hx.1 (mul_nonneg (inv_pos.2 hr.1).le hz.1),
      add_nonneg hx.2 (mul_nonneg (inv_pos.2 hr.1).le hz.2)⟩
    have := normalized_variable_ratio _ _ hx k r hr.2
    rw [smul_add, smul_inv_smul₀ hr.1.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at this
    exact ⟨k, this⟩
  have mono : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x + z) (y + z) ≤ w x y := fun x y z hx hy hz => by
    have := ((t0.const_sub 1).mul_const (w x y)).add (t0.mul_const (|x.1 - y.1| + |x.2 - y.2| * L 0))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    refine ge_of_tendsto this (char_coeff_map_range.mono fun r hr => ?_)
    refine (I.conv h hr.2 (tail_span x z hx hz r hr).2 (tail_span y z hy hz r hr).2).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ hr.1.le) _)
    simpa using build_step_result _ _ (tail_span x z hx hz r hr).1 (tail_span y z hy hz r hr).1
  let N : ℝ × ℝ → ℝ := fun v => sInf {c | ∃ x, 0 ≤ x ∧ 0 ≤ v + x ∧ w (v + x) x = c}
  have height_bound_implications : ∀ v x, 0 ≤ x → 0 ≤ v + x → N v ≤ w (v + x) x := fun v x a b =>
    csInf_le ⟨0, by rintro _ ⟨x, -, -, rfl⟩; exact I.cross_pair_norm h ..⟩ ⟨x, a, b, rfl⟩
  have ev : ∀ x : ℝ × ℝ, ∀ᶠ z in atTop, 0 ≤ x + z := fun x =>
    (eventually_ge_atTop (-x)).mono fun z hz => ⟨neg_le_iff_add_nonneg'.1 hz.1, neg_le_iff_add_nonneg'.1 hz.2⟩
  have N2 : ∀ u v, Tendsto (fun z => w (u + z) (v + z)) atTop (𝓝 (N (u - v))) := fun u v => by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [ev u, ev v] with z a b
      have := height_bound_implications (u - v) (v + z) b
      rw [show u - v + (v + z) = u + z by abel] at this; linarith [this a]
    · obtain ⟨x, hx⟩ := ((ev 0).and (ev (u - v))).exists
      obtain ⟨_, ⟨x, a, b, rfl⟩, k⟩ := exists_lt_of_csInf_lt (by exact ⟨_, x, by simpa using hx.1, hx.2, rfl⟩) hc
      filter_upwards [ev (v - x)] with z hz
      have := mono _ _ _ b a hz
      rw [show u - v + x + (v - x + z) = u + z by abel, show x + (v - x + z) = v + z by abel] at this
      linarith
  have projective_three_points : ∀ v c, (∀ z, 0 ≤ z → 0 ≤ v + z → w (v + z) z = c) → N v = c := fun v c H => by
    have := N2 v 0
    rw [sub_zero] at this
    refine tendsto_nhds_unique_of_eventuallyEq this tendsto_const_nhds ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *; exact H z a b
  have ideal_power_membership : ∀ r ∈ Icc (0:ℝ) 1, ∀ v, N (r • v) = r * N v := fun r hr v => by
    have a := N2 (r • v) 0; have b := (N2 v 0).const_mul r
    rw [sub_zero] at a b
    refine tendsto_nhds_unique_of_eventuallyEq a b ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *
    rw [I.comm h, I.comm h (v + z), ← (normalized_variable_ratio _ _ a b r hr).1]
    congr 1; module
  refine ⟨N, ⟨I.lim atTop _ (fun z => I.pull h (· + z)) N2, fun r hr v => ?_, projective_three_points _ _ ?_⟩, projective_three_points _ _ ?_, fun a ha => ?_⟩
  · rcases le_total r 1 with k | k
    · exact ideal_power_membership r ⟨hr, k⟩ v
    · have p : 0 < r := by linarith
      have := ideal_power_membership r⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ k⟩ (r • v)
      rw [inv_smul_smul₀ p.ne'] at this
      rw [this]; field_simp
  · rintro ⟨s, t⟩ a b
    refine le_antisymm (by simpa using build_step_result _ _ b a) ?_
    have := (t0.mul_const (2 * t * L 0)).const_sub 1
    rw [zero_mul, sub_zero] at this
    refine le_of_tendsto this (char_coeff_map_range.mono fun r hr => ?_)
    obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, -⟩ := tail_span (s, t) (1, 0) a ⟨zero_le_one, le_rfl⟩ r hr
    rw [I.comm h, add_comm, product_le_c_m_sq_one_le_cm]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at product_le_c_m_sq_both_le_m ⊢
    have e1 := derivation_vanishes_on_solutions s (s + r⁻¹) a.1 product_le_c_m_sq_both_le_m.1
    rw [sub_add_cancel_left, abs_neg, abs_of_pos (inv_pos.2 hr.1)] at e1
    have : r⁻¹ - 2 * t * L 0 ≤ w (s, t) (s + r⁻¹, t) := by
      linarith [monomial_real_component s 0 t a.1 le_rfl a.2, monomial_real_component _ 0 t product_le_c_m_sq_both_le_m.1 le_rfl a.2, I.triangular_map h (s, 0) (s, t) (s + r⁻¹, 0),
        I.triangular_map h (s, t) (s + r⁻¹, t) (s + r⁻¹, 0), I.comm h (s + r⁻¹, t) (s + r⁻¹, 0)]
    have := mul_le_mul_of_nonneg_left this hr.1.le
    rwa [mul_sub, mul_inv_cancel₀ hr.1.ne'] at this
  · rintro ⟨s, t⟩ a b
    simpa using monomial_real_component s (-1 + t) t a.1 b.2 (by linarith)
  · refine (height_bound_implications _ (1, 1) ⟨zero_le_one, zero_le_one⟩ ⟨by simp; linarith [ha.1], by simp⟩).trans ?_
    simpa [add_comm] using top a ha
end place_type_measure_minkowski_constructions.M
