import Proofs.valuation_tree_structure

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open bounded_height_framework.derivation_valuation_complex
open Classical

namespace valuation_approximation_graph

def canonical_submodule_pair {F : Type} [Field F] (T : Set F) (w w' : Valuation F Γ) : Prop :=
  ∃ len : ℝ, 0 < len ∧ ∀ g ∈ T, valuation_int_part (w' g) = -valuation_int_part (w g) ∧ log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) ∧
    (w g ≤ 1 ↔ w' g ≤ 1)

theorem valuation_equivalence_symm {F : Type} [Field F] {T : Set F} {w w' : Valuation F Γ} (h : canonical_submodule_pair T w w') :
    canonical_submodule_pair T w' w := by
  obtain ⟨len, hl, h⟩ := h
  refine ⟨len, hl, fun g hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h g hg
  refine ⟨by rw [h1]; ring, ?_, h3.symm⟩
  rw [h2, h1]
  push_cast
  ring

structure graph_structure {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (base : Set F) (T : A.I × PadicAlgCl p → Set F) (j : A.I) where
  V : Type
  finite : Finite V
  S : V → complex_structure_derivation_valuation_complex p (PadicAlgCl p) F D
  src : (Σ x, (S x).Dir) → A.I × PadicAlgCl p
  upper_set : ∀ e, A.dense_subspace_structure (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  edge : ∀ e e', Edge e e' → src e = src e' ∧ canonical_submodule_pair (T (src e)) ((S e.1).w e.2) ((S e'.1).w e'.2)
  port : Bool → Σ x, (S x).Dir
  port_source_eq : ∀ b, src (port b) = (j, 0)
  link : ∀ b, (b = false → A.c j ≠ 0) → ∀ w, (A.H j).Germ b w →
    canonical_submodule_pair (T (j, 0)) w ((S (port b).1).w (port b).2)
  kinds : ∀ e, (∃ e', Edge e e') ∨ (∃ b, (b = false → A.c j ≠ 0) ∧ e = port b) ∨
    A.is_valuation_derivation_framework_2 base (src e) ((S e.1).w e.2) ∨ A.valuation_admissibility_condition (T (src e)) (src e) ((S e.1).w e.2)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) (port true).1 x
  core : V → Prop
  up : ∀ x, (S x).Dir
  good_tuple_drop : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ approximation_data_structure_inner_product_convergence (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = good_tuple_drop e.1 b)
  nonzero_coeff : ∀ b, (b = false → A.c j ≠ 0) →
    (¬ core (port b).1 ∧ (port b).2 = up (port b).1) ∨
    (A.c j ≠ 0 ∧ core (port b).1 ∧ approximation_data_structure_inner_product_convergence (S (port b).1) (port b).2 ∧
      A.drop (j, 0) ((S (port b).1).w (port b).2) ≤ 0 ∧ ∃ b', (port b).2 = good_tuple_drop (port b).1 b')
  sum_val_inf : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, ∀ a, stabilized_up_to_n (A.c j) a → 0 < valuation_int_part ((A.H j).u a (g / h)) →
    ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ a, stabilized_up_to_n (A.c j) a → (∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0) →
    ∃ e, src e = (j, a) ∧ A.valuation_admissibility_condition (T (j, a)) (j, a) ((S e.1).w e.2)

section Cut
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D) (j : A.I)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def valuation_condition_def_valuation_approximation_graph (c a ρ : K) (o : Bool) : Prop := (stabilized_up_to_n c a ∨ a = 0) ∧ ρ ≠ 0 ∧
  if o then ‖ρ‖ < 1 ∧ ‖c‖ ≤ max ‖a‖ ‖ρ‖ else ‖ρ‖ ≤ 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖
def log_valuation_approximation (a ρ : K) (o : Bool) (w : Valuation F Γ) : Prop := ∀ g, g ≠ 0 → ∃ ε > (0 : ℝ), ∀ σ, good_sequence_properties (A.c j) a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε →
  log_cubed_bound ((A.H j).v a σ g) = log_cubed_bound (w g) - valuation_int_part (w g) * |Real.log ‖σ‖ - Real.log ‖ρ‖|

structure local_pick_structure (a ρ : K) (pick : K → K) where
  S : complex_structure_derivation_valuation_complex p K F D
  shift_by_neg_mean : S.Dir → K
  top : S.Dir
  make_residue_ball_data : K → S.Dir
  base_valuation : S.base_valuation = (A.H j).v a ρ
  side : ∀ d, log_valuation_approximation A j (shift_by_neg_mean d) ρ (d = top) (S.w d) ∧ S.δ d = (A.H j).δ (shift_by_neg_mean d)
  shift_by_neg_mean_2 : shift_by_neg_mean top = a
  h_pick_property : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → make_residue_ball_data b ≠ top ∧ shift_by_neg_mean (make_residue_ball_data b) = pick b
  all : ∀ d, d ≠ top → ‖shift_by_neg_mean d - a‖ ≤ ‖ρ‖ ∧ d = make_residue_ball_data (shift_by_neg_mean d)

namespace value_group_log_decomposition

theorem eq_mk_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [log_cubed_bound, valuation_int_part]

theorem gamma_order_anti_lex {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ (log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' ≤ valuation_int_part γ) := by
  rw [eq_mk_of_ne_zero h, eq_mk_of_ne_zero h', WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_le_toLex, neg_le_neg_iff]
  simp [log_cubed_bound, valuation_int_part]

theorem first_component_multiplicative {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by
  simp only [log_cubed_bound, one_ne_zero, ↓reduceDIte]
  rfl

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  simp only [valuation_int_part, one_ne_zero, ↓reduceDIte]
  rfl

theorem order_equiv_log_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = 0) (ho' : valuation_int_part γ' = 0) :
    γ ≤ γ' ↔ log_cubed_bound γ ≤ log_cubed_bound γ' := by
  rw [gamma_order_anti_lex h h', ho, ho']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem valuation_eq_of_ratio_close {v : Valuation F Γ} {x y : F} (h : v (x / y - 1) < 1) : v x = v y := by
  have h1 : v (x / y) = 1 := by
    have := Valuation.map_add_eq_of_lt_right v (x := x / y - 1) (y := 1) (by simpa using h)
    simpa using this
  have hy : v y ≠ 0 := by
    intro hy
    rw [Valuation.zero_iff] at hy
    simp [hy] at h1
  rw [map_div₀] at h1
  exact (div_eq_one_iff_eq hy).1 h1

theorem dense_norm_between {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂) (h1 : r₂ ≤ 1) :
    ∃ x : K, r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  obtain ⟨π, pi_ne_zero_2, h_level_bound⟩ := NormedField.exists_norm_lt_one K
  have hr₂ : 0 < r₂ := h0.trans h
  have zero_character_bounded_denominator : 0 ≤ r₁ / r₂ := (div_pos h0 hr₂).le
  have hq : r₁ / r₂ < 1 := (div_lt_one hr₂).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pi_ne_zero_2 hq
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq π n.succ_pos
  have h_y_pow_ne_zero : ‖y‖ ^ (n + 1) = ‖π‖ := by rw [← norm_pow, hy]
  have hs1 : ‖y‖ < 1 := by
    by_contra hc
    push_neg at hc
    have := one_le_pow₀ (n := n + 1) hc
    linarith
  have hsq : r₁ / r₂ < ‖y‖ := by
    by_contra hc
    push_neg at hc
    have h2 := pow_le_pow_left₀ (norm_nonneg y) hc (n + 1)
    have h3 : (r₁ / r₂) ^ (n + 1) ≤ (r₁ / r₂) ^ n := pow_le_pow_of_le_one zero_character_bounded_denominator hq.le (Nat.le_succ n)
    linarith
  have hs0 : 0 < ‖y‖ := zero_character_bounded_denominator.trans_lt hsq
  have ex : ∃ k : ℕ, ‖y‖ ^ k < r₂ := exists_pow_lt_of_lt_one hr₂ hs1
  refine ⟨y ^ Nat.find ex, ?_, by rw [norm_pow]; exact Nat.find_spec ex⟩
  have hk : Nat.find ex ≠ 0 := by
    intro hk
    have := Nat.find_spec ex
    rw [hk, pow_zero] at this
    linarith
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have exists_orthogonal_nilpotent_element : r₂ ≤ ‖y‖ ^ k := by
    have := Nat.find_min ex (m := k) (by omega)
    push_neg at this
    exact this
  rw [norm_pow, hk', pow_succ]
  have : r₁ / r₂ * r₂ = r₁ := div_mul_cancel₀ _ hr₂.ne'
  nlinarith

theorem of_target {c a ρ : K} {o : Bool} (h : valuation_condition_def_valuation_approximation_graph c a ρ o) {m : ℝ} (hm : 0 < m) :
    ∃ σ, good_sequence_properties c a σ ∧ (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) ∧
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < m := by
  obtain ⟨opaque_X_property_from_group_data, hρ, ho⟩ := h
  have h_delta_bound_4 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ho ⊢
    set r₁ := max (‖ρ‖ * Real.exp (-m)) (if ‖c‖ < ‖ρ‖ then ‖c‖ else 0) with hr₁
    have h1 : 0 < r₁ := lt_max_of_lt_left (mul_pos h_delta_bound_4 (Real.exp_pos _))
    have he : Real.exp (-m) < 1 := by
      have := Real.exp_lt_exp.2 (show -m < 0 by linarith)
      simpa using this
    have h2 : r₁ < ‖ρ‖ := by
      refine max_lt (by nlinarith) ?_
      split_ifs with hc
      · exact hc
      · exact h_delta_bound_4
    obtain ⟨σ, hs1, pfaffian_as_determinant_of_submatrix⟩ := dense_norm_between (p := p) h1 h2 ho.1
    have h_sigma_exists : 0 < ‖σ‖ := h1.trans hs1
    refine ⟨σ, ⟨opaque_X_property_from_group_data, norm_pos_iff.1 h_sigma_exists, pfaffian_as_determinant_of_submatrix.trans_le ho.1, ?_⟩, pfaffian_as_determinant_of_submatrix, ?_⟩
    · by_cases hc : ‖c‖ < ‖ρ‖
      · have : ‖c‖ ≤ r₁ := by
          rw [hr₁, ite_eq_left_iff.mpr (fun h' => absurd hc h')]
          exact le_max_right _ _
        exact lt_max_of_lt_right (this.trans_lt hs1)
      · have : ‖c‖ < ‖a‖ := by
          rcases lt_max_iff.1 ho.2 with h | h
          · exact h
          · exact absurd h hc
        exact lt_max_of_lt_left this
    · have hl : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log h_sigma_exists pfaffian_as_determinant_of_submatrix
      have linear_le_tower : Real.log (‖ρ‖ * Real.exp (-m)) < Real.log ‖σ‖ :=
        Real.log_lt_log (mul_pos h_delta_bound_4 (Real.exp_pos _)) ((le_max_left _ _).trans_lt hs1)
      rw [Real.log_mul h_delta_bound_4.ne' (Real.exp_pos _).ne', Real.log_exp] at linear_le_tower
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  · simp only [ite_true] at ho ⊢
    have he : 1 < Real.exp m := by
      have := Real.exp_lt_exp.2 hm
      simpa using this
    have h2 : ‖ρ‖ < min 1 (‖ρ‖ * Real.exp m) := lt_min ho.1 (by nlinarith)
    obtain ⟨σ, hs1, pfaffian_as_determinant_of_submatrix⟩ := dense_norm_between (p := p) h_delta_bound_4 h2 (min_le_left _ _)
    have h_sigma_exists : 0 < ‖σ‖ := h_delta_bound_4.trans hs1
    refine ⟨σ, ⟨opaque_X_property_from_group_data, norm_pos_iff.1 h_sigma_exists, pfaffian_as_determinant_of_submatrix.trans_le (min_le_left _ _), ?_⟩, hs1, ?_⟩
    · rcases opaque_X_property_from_group_data with ⟨-, hc0 | hca⟩ | rfl
      · rw [hc0, norm_zero]
        exact lt_max_of_lt_right h_sigma_exists
      · exact lt_max_of_lt_left hca
      · have := ho.2
        rw [norm_zero, max_eq_right (norm_nonneg _)] at this ⊢
        exact this.trans_lt hs1
    · have hl : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log h_delta_bound_4 hs1
      have linear_le_tower : Real.log ‖σ‖ < Real.log (‖ρ‖ * Real.exp m) :=
        Real.log_lt_log h_sigma_exists (pfaffian_as_determinant_of_submatrix.trans_le (min_le_right _ _))
      rw [Real.log_mul h_delta_bound_4.ne' (Real.exp_pos _).ne', Real.log_exp] at linear_le_tower
      rw [abs_sub_lt_iff]
      constructor <;> linarith

end value_group_log_decomposition

namespace value_group_log_decomposition

theorem ratio_mod_p {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : valuation_condition_def_valuation_approximation_graph (A.c j) a ρ o)
    (hw : log_valuation_approximation A j a ρ o w) {g : F} (hg : g ≠ 0) {α β δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ σ, good_sequence_properties (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → log_cubed_bound ((A.H j).v a σ g) = α + β * Real.log ‖σ‖) :
    (valuation_int_part (w g) : ℝ) = if o then -β else β := by
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨σ₁, ha₁, hs₁, hl₁⟩ := of_target (p := p) h (lt_min hε hδ)
  have hp₁ : 0 < ‖σ₁‖ := norm_pos_iff.2 ha₁.2.1
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have kernel_nonzero_3 : Real.log ‖σ₁‖ ≠ Real.log ‖ρ‖ := by
    intro he
    have := Real.log_injOn_pos (Set.mem_Ioi.2 hp₁) (Set.mem_Ioi.2 hρ) he
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hs₁
      linarith
    · simp only [ite_true] at hs₁
      linarith
  have ht₁ : 0 < |Real.log ‖σ₁‖ - Real.log ‖ρ‖| := abs_pos.2 (sub_ne_zero.2 kernel_nonzero_3)
  obtain ⟨σ₂, ha₂, hs₂, hl₂⟩ := of_target (p := p) h ht₁
  have hp₂ : 0 < ‖σ₂‖ := norm_pos_iff.2 ha₂.2.1
  have e₁ := hs σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_left _ _))
  have f₁ := hf σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_right _ _))
  have e₂ := hs σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_left _ _)))
  have f₂ := hf σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_right _ _)))
  cases o
  · simp only [Bool.false_eq_true, ite_false] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖σ₁‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₁ hs₁
    have l₂ : Real.log ‖σ₂‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₂ hs₂
    rw [abs_of_neg (sub_neg.2 l₁)] at e₁ hl₂
    rw [abs_of_neg (sub_neg.2 l₂)] at e₂ hl₂
    have key : (β - valuation_int_part (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith
  · simp only [ite_true] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖ρ‖ < Real.log ‖σ₁‖ := Real.log_lt_log hρ hs₁
    have l₂ : Real.log ‖ρ‖ < Real.log ‖σ₂‖ := Real.log_lt_log hρ hs₂
    rw [abs_of_pos (sub_pos.2 l₁)] at e₁ hl₂
    rw [abs_of_pos (sub_pos.2 l₂)] at e₂ hl₂
    have key : (β + valuation_int_part (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith

theorem mono {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : valuation_condition_def_valuation_approximation_graph (A.c j) a ρ o)
    (hw : log_valuation_approximation A j a ρ o w) (g g' : F)
    (hle : ∀ σ, good_sequence_properties (A.c j) a σ → (A.H j).v a σ g ≤ (A.H j).v a σ g') : w g ≤ w g' := by
  by_cases hg : g = 0
  · simp [hg]
  have hg0 : ∀ σ, (A.H j).v a σ g ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg
  by_cases hg' : g' = 0
  · obtain ⟨σ, ha, -, -⟩ := of_target (p := p) h one_pos
    have := hle σ ha
    rw [hg', map_zero, le_zero_iff] at this
    exact absurd this (hg0 σ)
  have gcd_ne_zero : ∀ σ, (A.H j).v a σ g' ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg'
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨ε', hε', hs'⟩ := hw g' hg'
  have key : ∀ m, 0 < m → ∃ t : ℝ, 0 < t ∧ t < m ∧
      log_cubed_bound (w g) - valuation_int_part (w g) * t ≤ log_cubed_bound (w g') - valuation_int_part (w g') * t := by
    intro m hm
    obtain ⟨σ, ha, theorem_aux, hl⟩ := of_target (p := p) h (lt_min hm (lt_min hε hε'))
    refine ⟨|Real.log ‖σ‖ - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 ?_),
      hl.trans_le (min_le_left _ _), ?_⟩
    · intro he
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 ha.2.1))
        (Set.mem_Ioi.2 (norm_pos_iff.2 h.2.1)) he
      cases o
      · simp only [Bool.false_eq_true, ite_false] at theorem_aux
        linarith
      · simp only [ite_true] at theorem_aux
        linarith
    · have hl' := hl.trans_le (min_le_right _ _)
      rw [← hs σ ha theorem_aux (hl'.trans_le (min_le_left _ _)),
        ← hs' σ ha theorem_aux (hl'.trans_le (min_le_right _ _)),
        ← order_equiv_log_le (hg0 σ) (gcd_ne_zero σ) ((A.H j).real _ _ _) ((A.H j).real _ _ _)]
      exact hle σ ha
  rw [gamma_order_anti_lex ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hg')]
  by_contra hn
  push_neg at hn
  obtain ⟨h1, h2⟩ := hn
  rcases h1.lt_or_eq with h1 | h1
  · set x : ℝ := (valuation_int_part (w g) : ℝ) - valuation_int_part (w g')
    set d := log_cubed_bound (w g) - log_cubed_bound (w g')
    have hd : 0 < d := sub_pos.2 h1
    obtain ⟨t, ht, htm, hk⟩ := key (d / (|x| + 1)) (div_pos hd (by positivity))
    rw [lt_div_iff₀ (by positivity)] at htm
    have : x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (le_abs_self x) ht.le
    nlinarith
  · have h3 := h2 h1.symm
    obtain ⟨t, ht, -, hk⟩ := key 1 one_pos
    have h4 : ((valuation_int_part (w g) : ℤ) : ℝ) < valuation_int_part (w g') := by exact_mod_cast h3
    rw [h1] at hk
    nlinarith

theorem v_eval_z_minus_inj_eq_inj_sigma {a σ : K} (hσ : good_sequence_properties (A.c j) a σ) :
    (A.H j).v a σ (A.z j - ι a) = (A.H j).v a σ (ι σ) := by
  have := (A.H j).iterated_derivation_evaluation a σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
    Polynomial.coeff_X_one, map_one] at this
  have hs : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hσ.2.1
  rw [map_div₀] at this
  exact (div_eq_one_iff_eq hs).1 this

theorem log_norm_of_inj_t (a σ t : K) : log_cubed_bound ((A.H j).v a σ (ι t)) = Real.log ‖t‖ := (A.H j).norm a σ t

end value_group_log_decomposition

namespace value_group_log_decomposition

theorem log_norm_of_z_j {a σ : K} (hσ : good_sequence_properties (A.c j) a σ) :
    log_cubed_bound ((A.H j).v a σ (A.z j)) = Real.log (max ‖a‖ ‖σ‖) := by
  by_cases ha : a = 0
  · subst ha
    have := v_eval_z_minus_inj_eq_inj_sigma A j hσ
    rw [map_zero, sub_zero] at this
    rw [this, log_norm_of_inj_t, norm_zero, max_eq_right (norm_nonneg _)]
  have h_sigma_exists : σ ≠ 0 := hσ.2.1
  have hsn : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact h_sigma_exists
  set b := a / σ with hb
  have corollary_Q : b ≠ 0 := div_ne_zero ha h_sigma_exists
  have hg := (A.H j).iterated_derivation_evaluation a σ hσ (Polynomial.X + Polynomial.C b)
  have e1 : Polynomial.aeval ((A.z j - ι a) / ι σ) (Polynomial.X + Polynomial.C b) =
      A.z j / ι σ := by
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hb, map_div₀]
    rw [← add_div, sub_add_cancel]
  have hcf : ∀ n, (Polynomial.X + Polynomial.C b).coeff n =
      (if n = 1 then 1 else 0) + (if n = 0 then b else 0) := by
    intro n
    simp [Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
  have hsup : (Polynomial.X + Polynomial.C b).support.sup
      (fun n => (A.H j).v a σ (ι ((Polynomial.X + Polynomial.C b).coeff n))) =
      max ((A.H j).v a σ (ι b)) 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n _
      rw [hcf]
      rcases n with _ | _ | n
      · simp
      · simp
      · simp
    · apply max_le
      · have h0 : (0 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simpa using corollary_Q
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h0
        simpa [hcf] using this
      · have h1 : (1 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simp
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h1
        simpa [hcf] using this
  rw [e1, hsup, map_div₀] at hg
  have number_field_height_bound_main : (A.H j).v a σ (ι b) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact corollary_Q
  have hpq_result : 0 < ‖σ‖ := norm_pos_iff.2 h_sigma_exists
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have norm_b_ne_zero : ‖b‖ = ‖a‖ / ‖σ‖ := by rw [hb, norm_div]
  rcases le_total ‖a‖ ‖σ‖ with hle | hle
  · have boolean_component_weight : (A.H j).v a σ (ι b) ≤ 1 := by
      rw [order_equiv_log_le number_field_height_bound_main one_ne_zero ((A.H j).real _ _ _) one_valuation_int_part_algebraic_laws, log_norm_of_inj_t, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
      apply Real.log_nonpos (norm_nonneg _)
      rw [norm_b_ne_zero]
      exact div_le_one_of_le₀ hle hpq_result.le
    rw [max_eq_right boolean_component_weight] at hg
    rw [(div_eq_one_iff_eq hsn).1 hg, log_norm_of_inj_t, max_eq_right hle]
  · have boolean_component_weight : 1 ≤ (A.H j).v a σ (ι b) := by
      rw [order_equiv_log_le one_ne_zero number_field_height_bound_main one_valuation_int_part_algebraic_laws ((A.H j).real _ _ _), log_norm_of_inj_t, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
      apply Real.log_nonneg
      rw [norm_b_ne_zero]
      exact (one_le_div hpq_result).2 hle
    rw [max_eq_left boolean_component_weight, hb, map_div₀, map_div₀] at hg
    rw [div_left_inj' hsn] at hg
    rw [hg, log_norm_of_inj_t, max_eq_left hle]

end value_group_log_decomposition

namespace value_group_log_decomposition

theorem derivative_valuation_dichotomy {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : valuation_condition_def_valuation_approximation_graph (A.c j) a ρ o)
    (hw : log_valuation_approximation A j a ρ o w) :
    (valuation_int_part (w (D (A.z j))) = 0 ∨ valuation_int_part (w (D (A.z j))) = valuation_int_part (w (A.z j - ι a))) ∧
      (A.c j ≠ 0 → a = 0 → valuation_int_part (w (D (A.z j))) = valuation_int_part (w (A.z j - ι a))) := by
  obtain ⟨κ, hκ, hst⟩ := A.nondegeneracy_valuation j
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hDz : D (A.z j) ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := of_target (p := p) h one_pos
    intro he
    have := hst a σ ha
    rw [he, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hL : ∀ σ, good_sequence_properties (A.c j) a σ → log_cubed_bound ((A.H j).v a σ (D (A.z j))) =
      Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log (max ‖a‖ ‖σ‖) := by
    intro σ ha
    have e := valuation_eq_of_ratio_close (hst a σ ha)
    have kernel_nonzero_3 : (A.H j).v a σ (ι κ * if A.c j = 0 then 1 else A.z j) ≠ 0 := by
      rw [← e, Valuation.ne_zero_iff]
      exact hDz
    rw [map_mul] at kernel_nonzero_3
    rw [e, map_mul, first_component_multiplicative (left_ne_zero_of_mul kernel_nonzero_3) (right_ne_zero_of_mul kernel_nonzero_3), log_norm_of_inj_t]
    split_ifs
    · rw [map_one, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
    · rw [log_norm_of_z_j A j ha]
  have norm_nonneg_z : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := of_target (p := p) h one_pos
    intro he
    have := v_eval_z_minus_inj_eq_inj_sigma A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := ratio_mod_p A j h hw norm_nonneg_z (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [v_eval_z_minus_inj_eq_inj_sigma A j ha, log_norm_of_inj_t]; ring)
  have one : ∀ δ, 0 < δ → (∀ σ, good_sequence_properties (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j ≠ 0 ∧ ‖a‖ ≤ ‖σ‖) →
      valuation_int_part (w (D (A.z j))) = valuation_int_part (w (A.z j - ι a)) := by
    intro δ hδ hσ
    have h2 := ratio_mod_p A j h hw hDz (α := Real.log ‖κ‖) (β := 1) hδ (fun σ ha hs hl => by
      obtain ⟨hc, hle⟩ := hσ σ ha hs hl
      rw [hL σ ha, max_eq_right hle]
      simp [hc])
    rw [← h1] at h2
    exact_mod_cast h2
  have zero : ∀ δ, 0 < δ → (∀ σ, good_sequence_properties (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j = 0 ∨ ‖σ‖ ≤ ‖a‖) →
      valuation_int_part (w (D (A.z j))) = 0 := by
    intro δ hδ hσ
    have h2 := ratio_mod_p A j h hw hDz (α := Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log ‖a‖)
      (β := 0) hδ (fun σ ha hs hl => by
        rw [hL σ ha]
        rcases hσ σ ha hs hl with hc | hle
        · simp [hc]
        · split_ifs
          · ring
          · rw [max_eq_left hle]
            ring)
    have : (valuation_int_part (w (D (A.z j))) : ℝ) = 0 := by
      rw [h2]
      split_ifs <;> simp
    exact_mod_cast this
  by_cases hc : A.c j = 0
  · exact ⟨Or.inl (zero 1 one_pos fun _ _ _ _ => Or.inl hc), fun h' => absurd hc h'⟩
  by_cases ha0 : a = 0
  · have e := one 1 one_pos fun σ _ _ _ => ⟨hc, by rw [ha0, norm_zero]; exact norm_nonneg _⟩
    exact ⟨Or.inr e, fun _ _ => e⟩
  refine ⟨?_, fun _ h' => absurd h' ha0⟩
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha0
  rcases lt_trichotomy ‖a‖ ‖ρ‖ with hlt | heq | hgt
  · have nonvanishing_log_representation : Real.log ‖a‖ < Real.log ‖ρ‖ := Real.log_lt_log hap hlt
    refine Or.inr (one _ (sub_pos.2 nonvanishing_log_representation) fun σ ha _ hl => ⟨hc, ?_⟩)
    have hpq_result : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hap hpq_result).1 (by linarith)).le
  · cases o
    · refine Or.inl (zero 1 one_pos fun σ _ hs _ => Or.inr ?_)
      simp only [Bool.false_eq_true, ite_false] at hs
      rw [heq]
      exact hs.le
    · refine Or.inr (one 1 one_pos fun σ _ hs _ => ⟨hc, ?_⟩)
      simp only [ite_true] at hs
      rw [heq]
      exact hs.le
  · have nonvanishing_log_representation : Real.log ‖ρ‖ < Real.log ‖a‖ := Real.log_lt_log hρ hgt
    refine Or.inl (zero _ (sub_pos.2 nonvanishing_log_representation) fun σ ha _ hl => Or.inr ?_)
    have hpq_result : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hpq_result hap).1 (by linarith)).le

end value_group_log_decomposition

theorem value_group_log_decomposition {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : valuation_condition_def_valuation_approximation_graph (A.c j) a ρ o) (hw : log_valuation_approximation A j a ρ o w) :
    A.dense_subspace_structure (j, a) w ∧ A.drop (j, a) w ≤ 1 ∧ (A.c j ≠ 0 → a = 0 → A.drop (j, a) w ≤ 0) ∧
      (o = true → A.drop (j, a) w ≤ 0) := by
  have norm_nonneg_z : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := value_group_log_decomposition.of_target (p := p) h one_pos
    intro he
    have := value_group_log_decomposition.v_eval_z_minus_inj_eq_inj_sigma A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := value_group_log_decomposition.ratio_mod_p A j h hw norm_nonneg_z (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [value_group_log_decomposition.v_eval_z_minus_inj_eq_inj_sigma A j ha, value_group_log_decomposition.log_norm_of_inj_t]; ring)
  have hn1 : valuation_int_part (w (A.z j - ι a)) = if o then -1 else 1 := by
    cases o
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      exact_mod_cast h1
    · simp only [ite_true] at h1 ⊢
      exact_mod_cast h1
  obtain ⟨h2, h3⟩ := value_group_log_decomposition.derivative_valuation_dichotomy A j h hw
  have hd : A.drop (j, a) w = valuation_int_part (w (A.z j - ι a)) - valuation_int_part (w (D (A.z j))) := rfl
  refine ⟨⟨h.1, ?_, fun g g' hle => value_group_log_decomposition.mono A j h hw g g' hle⟩, ?_, ?_, ?_⟩
  · show Odd (valuation_int_part (w (A.z j - ι a)))
    rw [hn1]
    cases o <;> decide
  · rw [hd]
    rcases h2 with e | e <;> rw [e] <;> cases o <;> simp [hn1]
  · intro hc ha
    rw [hd, h3 hc ha]
    simp
  · intro ho
    subst ho
    rw [hd]
    rcases h2 with e | e <;> rw [e] <;> simp [hn1]

theorem germ_implies {b : Bool} {w : Valuation F Γ} (hw : (A.H j).Germ b w) :
    log_valuation_approximation A j 0 (if b then 1 else A.c j) (!b) w := by
  obtain ⟨hc, hw⟩ := hw
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hw g hg
  have hm0 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm1 : max r (1 / 2) < (1 : ℝ) := max_lt hr1 (by norm_num)
  have hlm : Real.log (max r (1 / 2)) < 0 := Real.log_neg hm0 hm1
  refine ⟨-Real.log (max r (1 / 2)), by linarith, ?_⟩
  intro σ hσ depth_bound_hypothesis hε
  have h_sigma_exists : (0 : ℝ) < ‖σ‖ := norm_pos_iff.mpr hσ.2.1
  cases b with
  | true =>
    simp only [Bool.not_true, ite_true, norm_one, Real.log_one, sub_zero] at depth_bound_hypothesis hε ⊢
    simp only [Bool.false_eq_true, ite_false] at depth_bound_hypothesis
    have nonvanishing_log_representation : Real.log ‖σ‖ < 0 := Real.log_neg h_sigma_exists depth_bound_hypothesis
    rw [abs_of_neg nonvanishing_log_representation] at hε ⊢
    have hgt : max r (1 / 2) < ‖σ‖ := (Real.log_lt_log_iff hm0 h_sigma_exists).mp (by linarith)
    have h := hr σ hσ (by simpa using lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [ite_true] at h
    rw [h]
    ring
  | false =>
    have hc' : A.c j ≠ 0 := hc rfl
    have hc0 : (0 : ℝ) < ‖A.c j‖ := norm_pos_iff.mpr hc'
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at depth_bound_hypothesis hε ⊢
    have nonvanishing_log_representation : Real.log ‖A.c j‖ < Real.log ‖σ‖ := Real.log_lt_log hc0 depth_bound_hypothesis
    rw [abs_of_pos (by linarith)] at hε ⊢
    have zero_character_bounded_denominator : (0 : ℝ) < ‖A.c j‖ / ‖σ‖ := div_pos hc0 h_sigma_exists
    have q_ne_zero_2 : Real.log (‖A.c j‖ / ‖σ‖) = Real.log ‖A.c j‖ - Real.log ‖σ‖ :=
      Real.log_div hc0.ne' h_sigma_exists.ne'
    have hgt : max r (1 / 2) < ‖A.c j‖ / ‖σ‖ :=
      (Real.log_lt_log_iff hm0 zero_character_bounded_denominator).mp (by rw [q_ne_zero_2]; linarith)
    have h := hr σ hσ (by
      simp only [Bool.false_eq_true, ite_false, norm_div]
      exact lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [Bool.false_eq_true, ite_false, norm_div] at h
    rw [h, q_ne_zero_2]
    ring


namespace hensel_lift_convergence
open Polynomial

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem gamma_mk_ne_zero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem real_part_mk (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  unfold log_cubed_bound; rw [dif_neg (gamma_mk_ne_zero x k)]; rfl

theorem int_part_mk (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  unfold valuation_int_part; rw [dif_neg (gamma_mk_ne_zero x k)]; rfl

theorem nonzero_gamma_decomposes {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem eq_mk_of_ne_zero {γ : Γ} (h : γ ≠ 0) : γ = mk (log_cubed_bound γ) (-valuation_int_part γ) := by
  obtain ⟨x, k, rfl⟩ := nonzero_gamma_decomposes h
  rw [real_part_mk, int_part_mk, neg_neg]

theorem mk_lt_iff {x y : ℝ} {k m : ℤ} : mk x k < mk y m ↔ x < y ∨ x = y ∧ k < m := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := real_part_mk 0 0

theorem first_component_multiplicative {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : log_cubed_bound (γ * δ) = log_cubed_bound γ + log_cubed_bound δ := by
  obtain ⟨x, k, rfl⟩ := nonzero_gamma_decomposes hγ
  obtain ⟨y, m, rfl⟩ := nonzero_gamma_decomposes hδ
  show log_cubed_bound (mk (x + y) (k + m)) = _
  rw [real_part_mk, real_part_mk, real_part_mk]

theorem valuation_embedding_unit {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {t : K} (ht : t ≠ 0) : u (ι t) = 1 := by
  have h0 : u (ι t) ≠ 0 := (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero (algebraMap K F)).2 ht)
  rw [eq_mk_of_ne_zero h0, hu.1, hu.2, neg_zero]; rfl

theorem valuation_lt_one_and_ne_zero {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : valuation_int_part (u x) = 1) :
    u x ≠ 0 ∧ u x < 1 := by
  have h0 : u x ≠ 0 := by
    intro h; rw [h] at hx; simp [valuation_int_part] at hx
  refine ⟨h0, ?_⟩
  rw [eq_mk_of_ne_zero h0, hu.1, hx]
  show mk 0 (-1) < mk 0 0
  rw [mk_lt_iff]; right; exact ⟨rfl, by norm_num⟩

theorem valuation_shift_unit {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {z : F} {a r : K}
    (ha : valuation_int_part (u (z - ι a)) = 1) (hr : r ≠ a) : u (z - ι r) = 1 := by
  have h1 := (valuation_lt_one_and_ne_zero hu ha).2
  have h2 : u (ι (a - r)) = 1 := valuation_embedding_unit hu (sub_ne_zero.2 (Ne.symm hr))
  have e : z - ι r = (z - ι a) + ι (a - r) := by rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right u (by rw [h2]; exact h1), h2]

theorem valuation_product_roots {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {z : F} {a : K}
    (ha : valuation_int_part (u (z - ι a)) = 1) (s : Multiset K) :
    u ((s.map fun r => z - ι r).prod) = u (z - ι a) ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, Multiset.count_cons]
    by_cases h : r = a
    · subst h; simp [pow_succ, mul_comm]
    · rw [valuation_shift_unit hu ha h, if_neg (Ne.symm h), one_mul, add_zero]

theorem aeval_factorization_value_group_canonical_form (z : F) (P : K[X]) :
    aeval z P = ι P.leadingCoeff * (P.roots.map fun r => z - ι r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem root_count_inequality {D' : Derivation K F F} {z : F} {c : K} (H : valuation_family_structure D' z c) {g : F} {P Q : K[X]}
    {a t : K} (ha : stabilized_up_to_n c a) (ht : ‖t‖ < 1)
    (hu : H.u a (g * aeval z Q / aeval z P - 1 - ι t) < 1) :
    aeval z P ≠ 0 ∧ aeval z Q ≠ 0 ∧ (H.u a g ≤ 1 → Q.roots.count a ≤ P.roots.count a) := by
  obtain ⟨intertwining_structured_decomposition_partition_3, specialized_chart_implication⟩ := H.place a ha
  have h1t : 1 + t ≠ 0 := by
    intro h0
    have : t = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht; exact lt_irrefl _ ht
  have hc1 := valuation_embedding_unit intertwining_structured_decomposition_partition_3 h1t
  have he : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← hc1]; apply Valuation.map_eq_of_sub_lt
    rw [hc1, map_add, map_one, ← sub_sub]; exact hu
  have kernel_nonzero_3 : g * aeval z Q / aeval z P ≠ 0 := by
    intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
  have hP : aeval z P ≠ 0 := by intro h0; apply kernel_nonzero_3; rw [h0, div_zero]
  have hQ : aeval z Q ≠ 0 := by intro h0; apply kernel_nonzero_3; rw [h0, mul_zero, zero_div]
  refine ⟨hP, hQ, fun hg => ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have h_log_height_nonneg_2 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨h0, hlt⟩ := valuation_lt_one_and_ne_zero intertwining_structured_decomposition_partition_3 specialized_chart_implication
  have delta_two_bound_valuation_quadratic_form_bounds_2 : H.u a (aeval z P) = H.u a (z - ι a) ^ P.roots.count a := by
    rw [aeval_factorization_value_group_canonical_form, map_mul, valuation_embedding_unit intertwining_structured_decomposition_partition_3 (leadingCoeff_ne_zero.2 hP0), one_mul,
      valuation_product_roots intertwining_structured_decomposition_partition_3 specialized_chart_implication]
  have ring_of_integers_equiv_primitive_recursive_computability : H.u a (aeval z Q) = H.u a (z - ι a) ^ Q.roots.count a := by
    rw [aeval_factorization_value_group_canonical_form, map_mul, valuation_embedding_unit intertwining_structured_decomposition_partition_3 (leadingCoeff_ne_zero.2 h_log_height_nonneg_2), one_mul,
      valuation_product_roots intertwining_structured_decomposition_partition_3 specialized_chart_implication]
  have key : H.u a g * H.u a (z - ι a) ^ Q.roots.count a =
      H.u a (z - ι a) ^ P.roots.count a := by
    rw [← delta_two_bound_valuation_quadratic_form_bounds_2, ← ring_of_integers_equiv_primitive_recursive_computability, ← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have : H.u a (z - ι a) ^ P.roots.count a ≤ H.u a (z - ι a) ^ Q.roots.count a := by
    rw [← key]; exact mul_le_of_le_one_left zero_le' hg
  exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt).1 this

theorem valuation_norm_ordering {D' : Derivation K F F} {z : F} {c : K} (H : valuation_family_structure D' z c) (a σ : K) {x y : K}
    (h : ‖x‖ < ‖y‖) : H.v a σ (ι x) < H.v a σ (ι y) := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg x))
  have hy' : H.v a σ (ι y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hy)
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]; exact zero_lt_iff.2 hy'
  have hx' : H.v a σ (ι x) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx)
  rw [eq_mk_of_ne_zero hx', eq_mk_of_ne_zero hy', H.norm, H.norm, H.real, H.real, mk_lt_iff]
  left; exact Real.log_lt_log (norm_pos_iff.2 hx) h

theorem valuation_shift_identity_value_group_canonical_form {D' : Derivation K F F} {z : F} {c : K} (H : valuation_family_structure D' z c) {a σ : K}
    (h : good_sequence_properties c a σ) : H.v a σ (z - ι a) = H.v a σ (ι σ) := by
  have hσ : ι σ ≠ 0 := (_root_.map_ne_zero _).2 h.2.1
  have e : aeval ((z - ι a) / ι σ) (C σ * X) = z - ι a := by
    rw [map_mul, aeval_C, aeval_X]; field_simp
  rw [← e, H.iterated_derivation_evaluation a σ h, support_C_mul_X h.2.1, Finset.sup_singleton]
  simp

theorem valuation_root_log_formula {D' : Derivation K F F} {z : F} {c : K} (H : valuation_family_structure D' z c) {b σ : K}
    (h : good_sequence_properties c b σ) (r : K) (hr : ‖r - b‖ < ‖σ‖ ∨ ‖σ‖ < ‖r - b‖) :
    H.v b σ (z - ι r) ≠ 0 ∧
      log_cubed_bound (H.v b σ (z - ι r)) = if ‖r - b‖ < ‖σ‖ then Real.log ‖σ‖ else Real.log ‖r - b‖ := by
  have e : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rcases hr with hr | hr
  · have hlt : H.v b σ (ι (b - r)) < H.v b σ (z - ι b) := by
      rw [valuation_shift_identity_value_group_canonical_form H h]; apply valuation_norm_ordering; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, valuation_shift_identity_value_group_canonical_form H h, if_pos hr, H.norm]
    exact ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 h.2.1), rfl⟩
  · have hlt : H.v b σ (z - ι b) < H.v b σ (ι (b - r)) := by
      rw [valuation_shift_identity_value_group_canonical_form H h]; apply valuation_norm_ordering; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_right _ hlt, if_neg (not_lt.2 hr.le), H.norm,
      norm_sub_rev]
    have hn : ‖r - b‖ ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hr).ne'
    refine ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ?_), rfl⟩
    rw [← norm_ne_zero_iff, norm_sub_rev]; exact hn

theorem valuation_product_log_formula {D' : Derivation K F F} {z : F} {c : K} (H : valuation_family_structure D' z c) {b σ ρ : K}
    (h : good_sequence_properties c b σ) (sigma_lt_rho : ‖σ‖ < ‖ρ‖) (s : Multiset K)
    (hs : ∀ r ∈ s, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    H.v b σ ((s.map fun r => z - ι r).prod) ≠ 0 ∧
      log_cubed_bound (H.v b σ ((s.map fun r => z - ι r).prod)) =
        (s.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
          ((s.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | cons r s ih =>
    have ih := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
    have hr := hs r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    by_cases opaque_X_property_from_group_data : ‖r - b‖ < ‖ρ‖
    · obtain ⟨h1, h2⟩ := valuation_root_log_formula H h r (Or.inl (hr opaque_X_property_from_group_data))
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [first_component_multiplicative h1 ih.1, h2, ih.2, if_pos (hr opaque_X_property_from_group_data), Multiset.map_cons, Multiset.sum_cons,
        if_pos opaque_X_property_from_group_data, Multiset.filter_cons_of_pos (p := fun r => ‖r - b‖ < ‖ρ‖) _ opaque_X_property_from_group_data,
        Multiset.card_cons]
      push_cast; ring
    · have hout : ‖σ‖ < ‖r - b‖ := lt_of_lt_of_le sigma_lt_rho (not_lt.1 opaque_X_property_from_group_data)
      obtain ⟨h1, h2⟩ := valuation_root_log_formula H h r (Or.inr hout)
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [first_component_multiplicative h1 ih.1, h2, ih.2, if_neg (not_lt.2 hout.le), Multiset.map_cons,
        Multiset.sum_cons, if_neg opaque_X_property_from_group_data,
        Multiset.filter_cons_of_neg (p := fun r => ‖r - b‖ < ‖ρ‖) _ opaque_X_property_from_group_data]
      ring

theorem valuation_ratio_log_formula {D' : Derivation K F F} {z : F} {c : K} (H : valuation_family_structure D' z c) {g : F} {P Q : K[X]}
    {b σ ρ : K} (h : good_sequence_properties c b σ) (sigma_lt_rho : ‖σ‖ < ‖ρ‖) (permuted_u_nonzero : g ≠ 0) (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0) (boolean_component_weight : H.v b σ (g * aeval z Q / aeval z P - 1) < 1)
    (hs : ∀ r ∈ P.roots + Q.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    log_cubed_bound (H.v b σ g) = Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
  have he : H.v b σ (g * aeval z Q / aeval z P) = 1 := by
    rw [← map_one (H.v b σ)]; apply Valuation.map_eq_of_sub_lt; rw [map_one]; exact boolean_component_weight
  have key : H.v b σ g * H.v b σ (aeval z Q) = H.v b σ (aeval z P) := by
    rw [← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have size : ∀ R : K[X], aeval z R ≠ 0 → (∀ r ∈ R.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) →
      log_cubed_bound (H.v b σ (aeval z R)) = Real.log ‖R.leadingCoeff‖ +
        (R.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
        ((R.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
    intro R hR hs'
    have r_nonneg : R ≠ 0 := by rintro rfl; exact hR (map_zero _)
    obtain ⟨h1, h2⟩ := valuation_product_log_formula H h sigma_lt_rho R.roots hs'
    have hl : H.v b σ (ι R.leadingCoeff) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 r_nonneg))
    rw [aeval_factorization_value_group_canonical_form, map_mul, first_component_multiplicative hl h1, H.norm, h2]; ring
  have hg0 : H.v b σ g ≠ 0 := (Valuation.ne_zero_iff _).2 permuted_u_nonzero
  have h_q_exists_4 : H.v b σ (aeval z Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have e := congrArg log_cubed_bound key
  rw [first_component_multiplicative hg0 h_q_exists_4, size P hP (fun r hr => hs r (Multiset.mem_add.2 (Or.inl hr))),
    size Q hQ (fun r hr => hs r (Multiset.mem_add.2 (Or.inr hr)))] at e
  linear_combination e

theorem bound (s : Multiset K) (b : K) {X : ℝ} (hX : 0 < X) :
    ∃ R : ℝ, 0 ≤ R ∧ R < X ∧ ∀ r ∈ s, ‖r - b‖ < X → ‖r - b‖ ≤ R := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hX, by simp⟩
  | cons r s ih =>
    obtain ⟨R, h0, h1, h2⟩ := ih
    by_cases hr : ‖r - b‖ < X
    · refine ⟨max R ‖r - b‖, le_max_of_le_left h0, max_lt h1 hr, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact le_max_right _ _
      · exact le_max_of_le_left (h2 r' hr' hx)
    · refine ⟨R, h0, h1, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact absurd hx hr
      · exact h2 r' hr' hx

theorem dense_norm_between {ρ : K} {R : ℝ} (h0 : 0 ≤ R) (h : R < ‖ρ‖) : ∃ σ : K, R < ‖σ‖ ∧ ‖σ‖ < ‖ρ‖ := by
  have hρ : 0 < ‖ρ‖ := lt_of_le_of_lt h0 h
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
  have ht : R / ‖ρ‖ < 1 := (div_lt_one hρ).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 ht
  have quadratic_form_real_part_nonnegativity : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | quadratic_form_real_part_nonnegativity
    · rw [pow_zero] at hn; linarith
    · exact quadratic_form_real_part_nonnegativity
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x quadratic_form_real_part_nonnegativity
  have hna : ‖a‖ ^ n = ‖x‖ := by rw [← norm_pow, ha]
  have imaginary_part_inequality : ‖a‖ < 1 := by
    by_contra hc; replace hc := not_lt.1 hc
    have := one_le_pow₀ (n := n) hc
    linarith
  have main_implication_one_holds_number_theoretic_transfer : R / ‖ρ‖ < ‖a‖ := by
    by_contra hc; replace hc := not_lt.1 hc
    have := pow_le_pow_left₀ (norm_nonneg a) hc n
    linarith
  refine ⟨ρ * a, ?_, ?_⟩
  · rw [norm_mul, mul_comm]; exact (div_lt_iff₀ hρ).1 main_implication_one_holds_number_theoretic_transfer
  · rw [norm_mul]
    calc ‖ρ‖ * ‖a‖ < ‖ρ‖ * 1 := by gcongr
      _ = ‖ρ‖ := mul_one _

end hensel_lift_convergence


theorem hensel_lift_convergence {b ρ : K} {w : Valuation F Γ} (base : Set F) (h : valuation_condition_def_valuation_approximation_graph (A.c j) b ρ false) (hw : log_valuation_approximation A j b ρ false w)
    (hz : ∀ a, ‖a - b‖ < ‖ρ‖ → stabilized_up_to_n (A.c j) a ∧ ∀ g ∈ base, valuation_int_part ((A.H j).u a g) = 0) : A.is_valuation_derivation_framework_2 base (j, b) w := by
  have h_delta_bound_4 : ρ ≠ 0 := h.2.1
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.2 h_delta_bound_4
  have h3 : ‖ρ‖ ≤ 1 ∧ ‖A.c j‖ < max ‖b‖ ‖ρ‖ := by simpa using h.2.2
  refine ⟨{a | ‖a - b‖ < ‖ρ‖}, fun a ha => hz a ha, fun g hg => ?_⟩
  by_cases permuted_u_nonzero : g = 0
  · rw [permuted_u_nonzero, map_zero]; simp [valuation_int_part]
  obtain ⟨P, Q, boolean_component_weight, hu⟩ := (A.H j).split g permuted_u_nonzero
  have h_place_height_2 : ‖b - b‖ < ‖ρ‖ := by rw [sub_self, norm_zero]; exact rho_pos
  obtain ⟨t, ht, htu⟩ := hu b (hz b h_place_height_2).1
  obtain ⟨hP, hQ, -⟩ := hensel_lift_convergence.root_count_inequality (A.H j).tovaluation_family_structure (hz b h_place_height_2).1 ht htu
  have hle : (Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖) ≤
      (P.roots.filter fun r => ‖r - b‖ < ‖ρ‖) := by
    rw [Multiset.le_iff_count]; intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · obtain ⟨t', ht', h_exists_t_prime⟩ := hu a (hz a ha).1
      exact (hensel_lift_convergence.root_count_inequality (A.H j).tovaluation_family_structure (hz a ha).1 ht' h_exists_t_prime).2.2 (hg a ha)
    · exact le_rfl
  obtain ⟨ε, hε, depth_bound_hypothesis⟩ := hw g permuted_u_nonzero
  obtain ⟨R, r_nonneg, rho_r_eq_zero, hR⟩ := hensel_lift_convergence.bound (P.roots + Q.roots) b rho_pos
  set galois_root_adjoin := max R (max (‖ρ‖ * Real.exp (-ε)) (if ‖A.c j‖ < ‖ρ‖ then ‖A.c j‖ else 0)) with term_xnnsrs
  have h_galois_bound : galois_root_adjoin < ‖ρ‖ := by
    refine max_lt rho_r_eq_zero (max_lt ?_ ?_)
    · exact mul_lt_of_lt_one_right rho_pos (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε))
    · split_ifs with hc
      · exact hc
      · exact rho_pos
  have valuation_compat : 0 ≤ galois_root_adjoin := le_max_of_le_left r_nonneg
  have key : ∀ σ : K, galois_root_adjoin < ‖σ‖ → ‖σ‖ < ‖ρ‖ →
      log_cubed_bound (w g) - valuation_int_part (w g) * (Real.log ‖ρ‖ - Real.log ‖σ‖) =
      Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
    intro σ hσ sigma_lt_rho
    have pos_diff_sum : 0 < ‖σ‖ := lt_of_le_of_lt valuation_compat hσ
    have h_sigma_exists : σ ≠ 0 := norm_pos_iff.1 pos_diff_sum
    have hadm : good_sequence_properties (A.c j) b σ := by
      refine ⟨h.1, h_sigma_exists, lt_of_lt_of_le sigma_lt_rho h3.1, ?_⟩
      by_cases hc : ‖A.c j‖ < ‖ρ‖
      · have : ‖A.c j‖ ≤ galois_root_adjoin := le_max_of_le_right (le_max_of_le_right (by rw [if_pos hc]))
        exact lt_max_of_lt_right (lt_of_le_of_lt this hσ)
      · rcases lt_max_iff.1 h3.2 with h4 | h4
        · exact lt_max_of_lt_left h4
        · exact absurd h4 hc
    have nonvanishing_log_representation : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log pos_diff_sum sigma_lt_rho
    have h_log_two_nonneg : Real.log ‖ρ‖ - ε < Real.log ‖σ‖ := by
      have h5 : ‖ρ‖ * Real.exp (-ε) < ‖σ‖ :=
        lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hσ
      have reduction_coordinate_height_dichotomy := Real.log_lt_log (by positivity) h5
      rw [Real.log_mul rho_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at reduction_coordinate_height_dichotomy
      linarith
    have hs := depth_bound_hypothesis σ hadm (by simpa using sigma_lt_rho)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    rw [abs_of_neg (by linarith)] at hs
    have log_height_upper_bound_height_bounds_and_monotonicity := hensel_lift_convergence.valuation_ratio_log_formula (A.H j).tovaluation_family_structure hadm sigma_lt_rho permuted_u_nonzero hP hQ (boolean_component_weight b σ hadm)
      (fun r hr opaque_X_property_from_group_data => lt_of_le_of_lt (le_trans (hR r hr opaque_X_property_from_group_data) (le_max_left _ _)) hσ)
    linear_combination log_height_upper_bound_height_bounds_and_monotonicity - hs
  obtain ⟨σ2, h_abs_bound_2, h2b⟩ := hensel_lift_convergence.dense_norm_between valuation_compat h_galois_bound
  obtain ⟨σ1, witness_exists_3, h1b⟩ := hensel_lift_convergence.dense_norm_between valuation_compat h_abs_bound_2
  have e1 := key σ1 witness_exists_3 (h1b.trans h2b)
  have e2 := key σ2 h_abs_bound_2 h2b
  have hl : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log (lt_of_le_of_lt valuation_compat witness_exists_3) h1b
  have hmul : ((valuation_int_part (w g) : ℝ) - (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
      ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ))) *
      (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 hmul with h7 | h7
  · have z_sub_x_ne_zero : ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) ≤
        ((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) := by
      exact_mod_cast Multiset.card_le_card hle
    have h_sub_ne_zero : (0 : ℝ) ≤ valuation_int_part (w g) := by linarith
    exact_mod_cast h_sub_ne_zero
  · linarith


namespace fiber_finite_with_base

theorem gamma_lt_one_when_val_positive {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [← toLex_ofLex (Multiplicative.toAdd x), ← toLex_zero, Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨by simpa using hl, by simp; omega⟩

theorem valuation_eq_one_if_unit {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_one, ofLex_zero]
  exact Prod.ext hl (by simp; omega)


theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  unfold valuation_int_part
  split <;> rfl

theorem valuation_embedding_unit {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {s : K} (hs : s ≠ 0) : u (ι s) = 1 :=
  valuation_eq_one_if_unit ((Valuation.ne_zero_iff u).mpr
    ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hs)) (hu.1 _) (hu.2 s)

theorem aeval_bounded_by_one {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : u x ≤ 1) (R : Polynomial K) :
    u (Polynomial.aeval x R) ≤ 1 := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add u _ _).trans (max_le hP hQ)
  | monomial n s =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    by_cases hs : s = 0
    · simp [hs]
    · rw [valuation_embedding_unit hu hs, one_mul]; exact pow_le_one' hx n

theorem aeval_eq_one_when_close {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} {a : K}
    (hx : 0 < valuation_int_part (u (x - ι a))) (P : Polynomial K) (hP : P.eval a ≠ 0) : u (Polynomial.aeval x P) = 1 := by
  have hlt : u (x - ι a) < 1 := by
    refine gamma_lt_one_when_val_positive ?_ (hu.1 _) hx
    intro h; rw [h] at hx; simp [valuation_int_part] at hx
  have hca : u (ι a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [valuation_embedding_unit hu ha]
  have hx1 : u x ≤ 1 := by
    have e : x = (x - ι a) + ι a := by ring
    rw [e]; exact (Valuation.map_add u _ _).trans (max_le hlt.le hca)
  have e := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at e
  rw [← e, map_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have h_j_bound_2 : u ((x - ι a) * Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) < u (ι (P.eval a)) := by
    rw [valuation_embedding_unit hu hP, map_mul]
    calc u (x - ι a) * u (Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) ≤ u (x - ι a) * 1 :=
          by gcongr; exact aeval_bounded_by_one hu hx1 _
      _ = u (x - ι a) := mul_one _
      _ < 1 := hlt
  rw [u.map_add_eq_of_lt_left h_j_bound_2, valuation_embedding_unit hu hP]

theorem fiber_finite_under_hypothesis {z : F} {c : K} (H : valuation_family_structure D z c) (g : F) :
    {a | stabilized_up_to_n c a ∧ valuation_int_part (H.u a g) ≠ 0}.Finite := by
  by_cases hg : g = 0
  · convert Set.finite_empty
    ext a
    simp [hg, valuation_int_part]
  obtain ⟨P, Q, -, hPQ⟩ := H.split g hg
  apply (P * Q).roots.toFinset.finite_toSet.subset
  rintro a ⟨ha, specialized_chart_implication⟩
  obtain ⟨t, ht, hut⟩ := hPQ a ha
  have hp := H.place a ha
  have height_eq_one_when_in_ring : (1 + t : K) ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hq : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - ι t) + ι (1 + t) := by
      rw [map_add, map_one]; ring
    rw [e, (H.u a).map_add_eq_of_lt_right (by rwa [valuation_embedding_unit hp.1 height_eq_one_when_in_ring]), valuation_embedding_unit hp.1 height_eq_one_when_in_ring]
  have hP : Polynomial.aeval z P ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hq; exact zero_ne_one hq
  have hQ : Polynomial.aeval z Q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div, map_zero] at hq; exact zero_ne_one hq
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have h_log_height_nonneg_2 : Q ≠ 0 := by rintro rfl; simp at hQ
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hP0 h_log_height_nonneg_2),
    Polynomial.IsRoot.def, Polynomial.eval_mul]
  by_contra kernel_nonzero_3
  have hx : 0 < valuation_int_part (H.u a (z - ι a)) := by rw [hp.2]; norm_num
  have h1 := aeval_eq_one_when_close hp.1 hx P (left_ne_zero_of_mul kernel_nonzero_3)
  have h2 := aeval_eq_one_when_close hp.1 hx Q (right_ne_zero_of_mul kernel_nonzero_3)
  rw [map_div₀, map_mul, h1, h2, mul_one, div_one] at hq
  exact specialized_chart_implication (by rw [hq]; exact one_valuation_int_part_algebraic_laws)

end fiber_finite_with_base

theorem fiber_finite_with_base (base : Set F) (hb : base.Finite) :
    {a | stabilized_up_to_n (A.c j) a ∧ ∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0}.Finite := by
  refine (hb.biUnion fun g _ => fiber_finite_with_base.fiber_finite_under_hypothesis (A.H j).tovaluation_family_structure g).subset ?_
  rintro a ⟨ha, g, hg, specialized_chart_implication⟩
  exact Set.mem_biUnion hg ⟨ha, specialized_chart_implication⟩

theorem dense_element_below_one (c : K) (hc : ‖c‖ < 1) : ∃ g : K, g ≠ 0 ∧ ‖c‖ < ‖g‖ ∧ ‖g‖ < 1 := by
  have hp : ‖(p : K)‖ = 1 / (p : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn : 0 < ‖(p : K)‖ := by rw [hp]; positivity
  have intertwining_structured_decomposition_partition_3 : ‖(p : K)‖ < 1 := by rw [hp, div_lt_one (by linarith)]; exact hp1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖c‖ ^ n < ‖(p : K)‖ := exists_pow_lt_of_lt_one hpn hc
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)
  have hgn : ‖g‖ ^ n = ‖(p : K)‖ := by rw [← norm_pow, hg]
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro rfl
    rw [norm_zero, zero_pow quadratic_form_real_part_nonnegativity] at hgn
    linarith
  · by_contra h
    have := pow_le_pow_left₀ (norm_nonneg g) (not_lt.1 h) n
    linarith
  · by_contra h
    have := one_le_pow₀ (n := n) (not_lt.1 h)
    linarith

theorem finite_norm_representatives (c : K) (hc : ‖c‖ < 1) (R : Set K) (hR : R.Finite) : ∃ G : Finset K, (∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1) ∧
    (∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g') ∧ (∃ g ∈ G, ‖c‖ < ‖g‖) ∧
    ∀ r ∈ R, r ≠ 0 → ‖r‖ < 1 → ∃ g ∈ G, ‖g‖ = ‖r‖ := by
  obtain ⟨permuted_u_nonzero, hg0, hcg, hg1⟩ := dense_element_below_one c hc
  let R' : Set K := {r | r ∈ R ∧ r ≠ 0 ∧ ‖r‖ < 1}
  have hR' : R'.Finite := hR.subset (fun r hr => hr.1)
  let N : Set ℝ := insert ‖permuted_u_nonzero‖ ((fun r => ‖r‖) '' R')
  have hN : N.Finite := (hR'.image _).insert _
  let f : ℝ → K := fun t => if t = ‖permuted_u_nonzero‖ then permuted_u_nonzero else
    if h : ∃ r ∈ R', ‖r‖ = t then h.choose else 0
  have hf : ∀ t ∈ N, ‖f t‖ = t ∧ f t ≠ 0 ∧ ‖f t‖ < 1 := by
    intro t ht
    rcases ht with rfl | ⟨r, hr, rfl⟩
    · have e : f ‖permuted_u_nonzero‖ = permuted_u_nonzero := if_pos rfl
      rw [e]
      exact ⟨rfl, hg0, hg1⟩
    · have hex : ∃ r' ∈ R', ‖r'‖ = ‖r‖ := ⟨r, hr, rfl⟩
      by_cases h : ‖r‖ = ‖permuted_u_nonzero‖
      · have e : f ‖r‖ = permuted_u_nonzero := if_pos h
        rw [e]
        exact ⟨h.symm, hg0, hg1⟩
      · have e : f ‖r‖ = hex.choose := by simp only [f, if_neg h, dif_pos hex]
        obtain ⟨hm, hn⟩ := hex.choose_spec
        rw [e]
        exact ⟨hn, hm.2.1, hm.2.2⟩
  refine ⟨hN.toFinset.image f, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    have ht' := hN.mem_toFinset.1 ht
    exact ⟨(hf t ht').2.1, (hf t ht').2.2⟩
  · intro g hg g' hg' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hg'
    rw [(hf t (hN.mem_toFinset.1 ht)).1, (hf t' (hN.mem_toFinset.1 ht')).1] at he
    rw [he]
  · have ht : ‖permuted_u_nonzero‖ ∈ N := Set.mem_insert _ _
    refine ⟨f ‖permuted_u_nonzero‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), ?_⟩
    rw [(hf _ ht).1]
    exact hcg
  · intro r hr hr0 hr1
    have ht : ‖r‖ ∈ N := Set.mem_insert_of_mem _ ⟨r, ⟨hr, hr0, hr1⟩, rfl⟩
    exact ⟨f ‖r‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), (hf _ ht).1⟩
end Cut

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
