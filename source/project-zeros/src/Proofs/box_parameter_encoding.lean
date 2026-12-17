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
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

structure box_parameter where
  bounded_complexity_in_range : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add box_parameter := ⟨fun p q => ⟨p.bounded_complexity_in_range + q.bounded_complexity_in_range, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def box_parameter.Le (p q : box_parameter) : Prop := p.bounded_complexity_in_range ≤ q.bounded_complexity_in_range ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def min_add_x {S : Type} (z : bool_vec T → ι → F) (a b : bool_vec T → S → F) : bool_vec T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (h i : ℕ) (p : box_parameter) [Fintype ι] (f : (bool_vec T → ι → F) → valuation_and_derivative_properties) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (bool_vec T → ι ⊕ Bool × S → F) → valuation_and_derivative_properties),
    card S ≤ p.S ∧ expressible_by_small_shifted_circuit_single p.s p.α B ∧
    (∀ x, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ support_in_range 0 (i + p.bounded_complexity_in_range) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h →
      approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p.bounded_complexity_in_range c (fun z (a b : bool_vec T → S → F) => f z * of_submodule (a = b))
        fun z a b => B (min_add_x z a b)

def decomposition_property_circuit_complexity_encoding_4 (s α a : ℕ) (f : (bool_vec T → ι → F) → valuation_and_derivative_properties) (g : (bool_vec T → κ → F) → valuation_and_derivative_properties) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (bool_vec T → ι ⊕ A → F) → valuation_and_derivative_properties) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @expressible_by_small_shifted_circuit_single Val.sub_base_case _ _ s α L ∧ (∀ x, is_sign_type_value (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧
    ∀ x, f x = ∑ u : bool_vec T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def product_with_bool_split {Q J coproduct_type Kv : Type} [Fintype Q] (x : bool_vec T → Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : valuation_and_derivative_properties :=
  ∏ g, ∏ q, well_typed_assignment fun p => x g (q, p)
def product_without_bool_split {Q J coproduct_type Kv : Type} [Fintype Q] (x : bool_vec T → Q × J × (coproduct_type ⊕ Kv) → F) : valuation_and_derivative_properties :=
  ∏ g, ∏ q, invariant_function_structure fun p => x g (q, p)
def product_no_Q_index {J coproduct_type Kv : Type} (x : bool_vec T → J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : valuation_and_derivative_properties :=
  well_typed_assignment (J := bool_vec T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (bool_vec T → ι → F) → valuation_and_derivative_properties) (g : (bool_vec T → κ → F) → valuation_and_derivative_properties) (x : bool_vec T → ι ⊕ κ → F) : valuation_and_derivative_properties :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (T h i : ℕ) (p : box_parameter)
def box_unified_bound (W N τ v : ℕ) : Prop :=
  ∀ (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card coproduct_type ≤ τ → card Kv ≤ v →
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
def box_combined_bound (W N b : ℕ) : Prop := ∀ (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card coproduct_type + card Kv ≤ b →
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p (product_without_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
def box_without_Q (N τ v : ℕ) : Prop := ∀ (J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv],
  card J ≤ N → card coproduct_type ≤ τ → card Kv ≤ v →
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p (product_no_Q_index (T := T) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
end

def flatness_parameters_condition (V : Val) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i₀ i₁ h ∧ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, sign_type_approximability (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.compatibility_condition_extension_data_boundedness j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D

private lemma box_parameter.param_add_componentwise (p q : box_parameter) :
    p + q = ⟨p.bounded_complexity_in_range + q.bounded_complexity_in_range, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (bool_vec T → ι → F) → valuation_and_derivative_properties} {g : (bool_vec T → κ → F) → valuation_and_derivative_properties}
  {k : (bool_vec T → κ' → F) → valuation_and_derivative_properties}
lemma decomposition_property_circuit_complexity_encoding_4.mono (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    decomposition_property_circuit_complexity_encoding_4 s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.sub_base_case
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma decomposition_property_circuit_complexity_encoding_4.trans (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) (H' : decomposition_property_circuit_complexity_encoding_4 s' α' a' g k) :
    decomposition_property_circuit_complexity_encoding_4 (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.sub_base_case
  have hφ : ∀ j, depends_on_single_coord ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).reindex_2 _
    | .inr b => depends_on_single_coord.block_to_move (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.reindex_2 _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => composition_preserves_property_circuit_complexity_encoding (hr' j) hφ, fun x => ?_⟩
  rw [e, sum_decompose_sum_type_circuit_complexity_encoding_3]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma decomposition_property_circuit_complexity_encoding_4.comp (r : (ι → F) → κ → F) (hr : ∀ j, depends_on_single_coord (r · j)) :
    decomposition_property_circuit_complexity_encoding_4 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.sub_base_case
  refine ⟨Empty, inferInstance, fun x => ∏ g : bool_vec T, (1 : valuation_and_derivative_properties), fun y => r (y ∘ Sum.inl), by simp,
    uniformly_expressible_family.depends_on constant_one_complexity, fun _ => is_sign_type_value.prod_finite fun _ => is_sign_type_value.stab_one, fun k => (hr k).reindex_2 _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i i₁ : ℕ} {p q : box_parameter}
private lemma Box.dual_resource_bound (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (e : p.Le q) (he : q.bounded_complexity_in_range = p.bounded_complexity_in_range) : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (e : p.Le q) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + q.bounded_complexity_in_range) h) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i q f := by
  have e1 := e.1
  refine Box.dual_resource_bound (p := {p with bounded_complexity_in_range := q.bounded_complexity_in_range}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.bounded_complexity_in_range = p.bounded_complexity_in_range + (q.bounded_complexity_in_range - p.bounded_complexity_in_range) := by omega
  show approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i q.bounded_complexity_in_range c _ _
  rw [hk]
  exact (hR c hc).trans (approximation_property_circuit_complexity_encoding.entropy_weight (hF.comp_2 (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (e : ∀ x, f' x = f x) : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.intro_2 (H : @expressible_by_small_shifted_circuit_single Val.sub_base_case _ _ s α f) (hf : ∀ x, is_sign_type_value (f x)) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (uniformly_expressible_family.property_unfolding H).reindex_2 _,
    fun x => ⟨by simpa using (hf _).ball_bounds, (hf _).bounded_complexity_in_range⟩, fun c _ =>
      (approximation_property_circuit_complexity_encoding.norm_self_le (fun z (a b : bool_vec T → Empty → F) => f z)).congr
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
    (L : (bool_vec T → (ι ⊕ Bool × S) ⊕ A → F) → valuation_and_derivative_properties)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, depends_on_single_coord (r · j)) (hL : expressible_by_small_shifted_circuit_single s α L)
    (hn : ∀ x, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ support_in_range 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h →
      approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i e c (fun z (a b : bool_vec T → S → F) => f z * of_submodule (a = b))
      fun z a b => ∑ u : bool_vec T → A → F, L (fun g => Sum.elim (min_add_x z a b g) (u g)) *
        g fun h => r (Sum.elim (min_add_x z a b h) (u h))) (H' : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h (i + e) p g) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, depends_on_single_coord ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map sum_map_inl_embedding id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).reindex_2 _
    | .inr q => depends_on_single_coord.block_to_move (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : bool_vec T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map sum_map_inl_embedding id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map sum_map_inl_embedding id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [box_parameter.param_add_componentwise, Fintype.card_sum]; omega,
    ((hL.reindex_2 _).mul (hB.comp _ hφ)).marginalize.mono (by simp only [box_parameter.param_add_componentwise]; omega)
      (by simp only [box_parameter.param_add_componentwise]; omega) fun _ _ => rfl,
    fun x => ⟨?_, support_in_range.marginalize fun u _ => ((hn _).2.mono le_rfl (by simp only [box_parameter.param_add_componentwise]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [box_parameter.param_add_componentwise]; omega))⟩, fun c hc => ?_⟩
  · refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((sum_bound_exponential (m := m + p.cm) fun u =>
      (mul_valuation_add (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [box_parameter.param_add_componentwise]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h := by simpa only [box_parameter.param_add_componentwise] using hc
  have h1 := ((H c (by omega)).box_expand (bool_vec T → S' → F)).transport_by_equiv (equiv_sum_collapse (bool_vec T) S S')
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
lemma Box.use (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) (H' : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p g) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.dual_resource_bound (Box.box_extend (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).reindex_2 _) ((uniformly_expressible_family.property_unfolding hL).reindex_2 _)
    (fun x => ⟨by simpa using (hs _).ball_bounds, (hs _).bounded_complexity_in_range⟩)
    (fun c _ => (approximation_property_circuit_complexity_encoding.norm_self_le _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (min_add_x z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [box_parameter.Le, box_parameter.param_add_componentwise, Fintype.card_empty]; omega
  · simp only [box_parameter.param_add_componentwise]; omega
lemma Box.both (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (H' : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h (i + p.bounded_complexity_in_range) q g) (hf : ∀ x, is_sign_type_value (f x))
    (hg : ∀ x, is_sign_type_value (g x)) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + (p.bounded_complexity_in_range + q.bounded_complexity_in_range)) h) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.dual_resource_bound (Box.box_extend (A := Empty) (S := S) (e := p.bounded_complexity_in_range) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => depends_on_single_coord.block_to_move _) (hB.reindex_2 _) (fun x => hn _)
    (fun c hc => ((hR c hc).property_weighted_restriction (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [circuit_complexity_encoding.both]; exact mul_right_comm _ _ _)
    | (simp only [box_parameter.Le, box_parameter.param_add_componentwise, Fintype.card_empty]; omega)
    | (simp only [box_parameter.param_add_componentwise]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.box_expand (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (bool_vec T → ι ⊕ Bool × S → F) → valuation_and_derivative_properties, expressible_by_small_shifted_circuit_single (p.s + card S) p.α B ∧
    (∀ x, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ support_in_range 0 (i + p.bounded_complexity_in_range) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h →
      approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p.bounded_complexity_in_range c (fun z (a b : bool_vec T → S → F) => f z * of_submodule (a = b))
        fun z a b => B (min_add_x z a b) := by
  obtain ⟨S₀, _, B, h_regulator_bound, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (h_regulator_bound.trans hS)
  let E : (bool_vec T → S → F) ≃ (bool_vec T → S₀ → F) × (bool_vec T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (equiv_sum_collapse _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      of_submodule ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.reindex_2 _).mul (function_equality_indicator_bound _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(mul_valuation_add (hn _).1 ((unit_norm_leq_one _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (is_sign_type_value.of_submodule _).bounded_complexity_in_range⟩,
    fun c hc => (((hR c hc).box_expand (bool_vec T → {s // s ∉ Set.range em} → F)).transport_by_equiv E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← indicator_equality_split, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding
