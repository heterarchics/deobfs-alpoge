module

public import Proofs.pairing_involution
public import Proofs.bounded_rank_factorization_2
public import Proofs.approximation_circuit_encoding
import Proofs.circuit_complexity_encoding_4
import Proofs.pushforward_sum_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

structure box_parameter where
  term_soudpy : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add box_parameter := ⟨fun p q => ⟨p.term_soudpy + q.term_soudpy, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def box_parameter.Le (p q : box_parameter) : Prop := p.term_soudpy ≤ q.term_soudpy ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def min_add_x {S : Type} (z : bool_vec T → ι → F) (a b : bool_vec T → S → F) : bool_vec T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (period_domain_seminorm_axiom_bundle : Frame) (h i : ℕ) (p : box_parameter) [Fintype ι] (f : (bool_vec T → ι → F) → p_adic_condition) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (bool_vec T → ι ⊕ Bool × S → F) → p_adic_condition),
    card S ≤ p.S ∧ expressible_by_small_shifted_circuit_single p.s p.α B ∧
    (∀ x, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ central_idempotent_structure 0 (i + p.term_soudpy) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + period_domain_seminorm_axiom_bundle.s ≤ h →
      is_morphism_data period_domain_seminorm_axiom_bundle h i p.term_soudpy c (fun z (a b : bool_vec T → S → F) => f z * lift_equiv (a = b))
        fun z a b => B (min_add_x z a b)

def decomposition_property_circuit_complexity_encoding_4 (s α a : ℕ) (f : (bool_vec T → ι → F) → p_adic_condition) (g : (bool_vec T → κ → F) → p_adic_condition) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (bool_vec T → ι ⊕ A → F) → p_adic_condition) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @expressible_by_small_shifted_circuit_single Val.multiplicative_map_preserves_nilpotent _ _ s α L ∧ (∀ x, is_sign_type_value (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧
    ∀ x, f x = ∑ u : bool_vec T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def product_with_bool_split {Q J hensel_lift_structure Kv : Type} [Fintype Q] (x : bool_vec T → Q × J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F) : p_adic_condition :=
  ∏ g, ∏ q, e7_structure fun p => x g (q, p)
def product_without_bool_split {Q J hensel_lift_structure Kv : Type} [Fintype Q] (x : bool_vec T → Q × J × (hensel_lift_structure ⊕ Kv) → F) : p_adic_condition :=
  ∏ g, ∏ q, invariant_function_structure fun p => x g (q, p)
def product_no_Q_index {J hensel_lift_structure Kv : Type} (x : bool_vec T → J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F) : p_adic_condition :=
  e7_structure (J := bool_vec T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (bool_vec T → ι → F) → p_adic_condition) (g : (bool_vec T → κ → F) → p_adic_condition) (x : bool_vec T → ι ⊕ κ → F) : p_adic_condition :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (period_domain_seminorm_axiom_bundle : Frame) (T h i : ℕ) (p : box_parameter)
def polynomial_growth_bound_matrix_dominated_growth (W N τ v : ℕ) : Prop :=
  ∀ (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card hensel_lift_structure ≤ τ → card Kv ≤ v →
    Box period_domain_seminorm_axiom_bundle h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
def box_combined_bound (W N b : ℕ) : Prop := ∀ (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card hensel_lift_structure + card Kv ≤ b →
    Box period_domain_seminorm_axiom_bundle h i p (product_without_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
def box_without_Q (N τ v : ℕ) : Prop := ∀ (J hensel_lift_structure Kv : Type) [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv],
  card J ≤ N → card hensel_lift_structure ≤ τ → card Kv ≤ v →
    Box period_domain_seminorm_axiom_bundle h i p (product_no_Q_index (T := T) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
end

def flatness_parameters_condition (V : Val) (period_domain_seminorm_axiom_bundle : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  period_domain_seminorm_axiom_bundle.Flat i₀ i₁ h ∧ period_domain_seminorm_axiom_bundle.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, sign_type_approximability (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.compatibility_condition_extension_data_boundedness j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ period_domain_seminorm_axiom_bundle.D

private lemma box_parameter.param_add_componentwise (p q : box_parameter) :
    p + q = ⟨p.term_soudpy + q.term_soudpy, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (bool_vec T → ι → F) → p_adic_condition} {g : (bool_vec T → κ → F) → p_adic_condition}
  {k : (bool_vec T → κ' → F) → p_adic_condition}
lemma decomposition_property_circuit_complexity_encoding_4.mono (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    decomposition_property_circuit_complexity_encoding_4 s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.multiplicative_map_preserves_nilpotent
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma decomposition_property_circuit_complexity_encoding_4.trans (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) (H' : decomposition_property_circuit_complexity_encoding_4 s' α' a' g k) :
    decomposition_property_circuit_complexity_encoding_4 (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.multiplicative_map_preserves_nilpotent
  have hφ : ∀ j, depends_on_single_coord ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).project_all _
    | .inr b => depends_on_single_coord.projection_2 (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.project_all _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => composition_preserves_property_circuit_complexity_encoding (hr' j) hφ, fun x => ?_⟩
  rw [e, sum_decompose_sum_type_circuit_complexity_encoding_3]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma decomposition_property_circuit_complexity_encoding_4.comp (r : (ι → F) → κ → F) (hr : ∀ j, depends_on_single_coord (r · j)) :
    decomposition_property_circuit_complexity_encoding_4 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.multiplicative_map_preserves_nilpotent
  refine ⟨Empty, inferInstance, fun x => ∏ g : bool_vec T, (1 : p_adic_condition), fun y => r (y ∘ Sum.inl), by simp,
    uniformly_expressible_family.unit_avoidance_subset constant_one_complexity, fun _ => is_sign_type_value.height_prod_le fun _ => is_sign_type_value.one_2, fun k => (hr k).project_all _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {period_domain_seminorm_axiom_bundle : Frame} {h i i₁ : ℕ} {p q : box_parameter}
private lemma Box.dual_resource_bound (H : Box period_domain_seminorm_axiom_bundle h i p f) (e : p.Le q) (he : q.term_soudpy = p.term_soudpy) : Box period_domain_seminorm_axiom_bundle h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box period_domain_seminorm_axiom_bundle h i p f) (e : p.Le q) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + q.term_soudpy) h) :
    Box period_domain_seminorm_axiom_bundle h i q f := by
  have e1 := e.1
  refine Box.dual_resource_bound (p := {p with term_soudpy := q.term_soudpy}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.term_soudpy = p.term_soudpy + (q.term_soudpy - p.term_soudpy) := by omega
  show is_morphism_data period_domain_seminorm_axiom_bundle h i q.term_soudpy c _ _
  rw [hk]
  exact (hR c hc).trans (is_morphism_data.entropy_weight (hF.sub_2 (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box period_domain_seminorm_axiom_bundle h i p f) (e : ∀ x, f' x = f x) : Box period_domain_seminorm_axiom_bundle h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.of_exists_and_bound (H : @expressible_by_small_shifted_circuit_single Val.multiplicative_map_preserves_nilpotent _ _ s α f) (hf : ∀ x, is_sign_type_value (f x)) :
    Box period_domain_seminorm_axiom_bundle h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (uniformly_expressible_family.property_unfolding H).project_all _,
    fun x => ⟨by simpa using (hf _).ball_bounds, (hf _).term_soudpy⟩, fun c _ =>
      (is_morphism_data.identity_2 (fun z (a b : bool_vec T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def sum_map_inl_embedding : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma comp_circuit_complexity_encoding_4 (z : bool_vec T → ι → F) (a b : bool_vec T → S ⊕ S' → F) (g : bool_vec T) :
    min_add_x z a b g ∘ sum_map_inl_embedding = min_add_x z (equiv_sum_collapse _ S S' a).1 (equiv_sum_collapse _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma sum_elim_circuit_complexity_encoding (w : bool_vec T → κ → F) (z : bool_vec T → ι → F) (a b : bool_vec T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => min_add_x z a b g (.inr (p.1, .inr p.2))) =
      min_add_x w (equiv_sum_collapse _ S S' a).2 (equiv_sum_collapse _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.box_extend {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (bool_vec T → (ι ⊕ Bool × S) ⊕ A → F) → p_adic_condition)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, depends_on_single_coord (r · j)) (hL : expressible_by_small_shifted_circuit_single s α L)
    (hn : ∀ x, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ central_idempotent_structure 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + period_domain_seminorm_axiom_bundle.s ≤ h →
      is_morphism_data period_domain_seminorm_axiom_bundle h i e c (fun z (a b : bool_vec T → S → F) => f z * lift_equiv (a = b))
      fun z a b => ∑ u : bool_vec T → A → F, L (fun g => Sum.elim (min_add_x z a b g) (u g)) *
        g fun h => r (Sum.elim (min_add_x z a b h) (u h))) (H' : Box period_domain_seminorm_axiom_bundle h (i + e) p g) :
    Box period_domain_seminorm_axiom_bundle h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, depends_on_single_coord ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map sum_map_inl_embedding id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).project_all _
    | .inr q => depends_on_single_coord.projection_2 (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : bool_vec T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map sum_map_inl_embedding id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map sum_map_inl_embedding id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [box_parameter.param_add_componentwise, Fintype.card_sum]; omega,
    ((hL.project_all _).mul (hB.comp _ hφ)).height_sum_le_bounded_arithmetic_instances_3.mono (by simp only [box_parameter.param_add_componentwise]; omega)
      (by simp only [box_parameter.param_add_componentwise]; omega) fun _ _ => rfl,
    fun x => ⟨?_, central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun u _ => ((hn _).2.mono le_rfl (by simp only [box_parameter.param_add_componentwise]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [box_parameter.param_add_componentwise]; omega))⟩, fun c hc => ?_⟩
  · refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((sum_bound_exponential (m := m + p.cm) fun u =>
      (mul_valuation_add (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [box_parameter.param_add_componentwise]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + period_domain_seminorm_axiom_bundle.s ≤ h := by simpa only [box_parameter.param_add_componentwise] using hc
  have h1 := ((H c (by omega)).pad_prefix (bool_vec T → S' → F)).transport_by_equiv (equiv_sum_collapse (bool_vec T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).derivative_region
    (fun z (a b : bool_vec T → S → F) (u : bool_vec T → A → F) => L fun g => Sum.elim (min_add_x z a b g) (u g))
    (fun z a b u g => r (Sum.elim (min_add_x z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_bound_exponential fun _ => (hn _).1).transport_by_equiv (equiv_sum_collapse (bool_vec T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [indicator_equality_split, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (min_add_x z a b g) u ∘ Sum.map sum_map_inl_embedding id =
      Sum.elim (min_add_x z (equiv_sum_collapse _ S S' a).1 (equiv_sum_collapse _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) (H' : Box period_domain_seminorm_axiom_bundle h i p g) :
    Box period_domain_seminorm_axiom_bundle h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.dual_resource_bound (Box.box_extend (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).project_all _) ((uniformly_expressible_family.property_unfolding hL).project_all _)
    (fun x => ⟨by simpa using (hs _).ball_bounds, (hs _).term_soudpy⟩)
    (fun c _ => (is_morphism_data.identity_2 _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (min_add_x z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [box_parameter.Le, box_parameter.param_add_componentwise, Fintype.card_empty]; omega
  · simp only [box_parameter.param_add_componentwise]; omega
lemma Box.both (H : Box period_domain_seminorm_axiom_bundle h i p f) (H' : Box period_domain_seminorm_axiom_bundle h (i + p.term_soudpy) q g) (hf : ∀ x, is_sign_type_value (f x))
    (hg : ∀ x, is_sign_type_value (g x)) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + (p.term_soudpy + q.term_soudpy)) h) :
    Box period_domain_seminorm_axiom_bundle h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.dual_resource_bound (Box.box_extend (A := Empty) (S := S) (e := p.term_soudpy) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => depends_on_single_coord.projection_2 _) (hB.project_all _) (fun x => hn _)
    (fun c hc => ((hR c hc).property_weighted_restriction (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [circuit_complexity_encoding.both]; exact mul_right_comm _ _ _)
    | (simp only [box_parameter.Le, box_parameter.param_add_componentwise, Fintype.card_empty]; omega)
    | (simp only [box_parameter.param_add_componentwise]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.pad_prefix (H : Box period_domain_seminorm_axiom_bundle h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (bool_vec T → ι ⊕ Bool × S → F) → p_adic_condition, expressible_by_small_shifted_circuit_single (p.s + card S) p.α B ∧
    (∀ x, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ central_idempotent_structure 0 (i + p.term_soudpy) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + period_domain_seminorm_axiom_bundle.s ≤ h →
      is_morphism_data period_domain_seminorm_axiom_bundle h i p.term_soudpy c (fun z (a b : bool_vec T → S → F) => f z * lift_equiv (a = b))
        fun z a b => B (min_add_x z a b) := by
  obtain ⟨S₀, _, B, h_regulator_bound, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (h_regulator_bound.trans hS)
  let E : (bool_vec T → S → F) ≃ (bool_vec T → S₀ → F) × (bool_vec T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (equiv_sum_collapse _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      lift_equiv ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.project_all _).mul (function_equality_indicator_bound _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(mul_valuation_add (hn _).1 ((unit_norm_leq_one _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (is_sign_type_value.lift_equiv _).term_soudpy⟩,
    fun c hc => (((hR c hc).pad_prefix (bool_vec T → {s // s ∉ Set.range em} → F)).transport_by_equiv E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← indicator_equality_split, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding
