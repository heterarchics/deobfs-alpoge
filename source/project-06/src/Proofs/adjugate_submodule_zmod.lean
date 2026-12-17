module

public import Proofs.quadratic_relation_sl2z

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def subgroup_type (p : ℕ) : Type := Sub p

abbrev cocycle_type (p : ℕ) := subgroup_type p → ℤ → mat2_zmod_p p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (mat2_zmod_p p) (subgroup_type p) (subgroup_type p) := ⟨fun g ψ => map_scalar_mult g 1 ψ⟩
instance : HMul (subgroup_type p) (mat2_zmod_p p) (subgroup_type p) := ⟨fun ψ h => map_scalar_mult 1 h ψ⟩
instance : Finite (subgroup_type p) := inferInstanceAs (Finite (Sub p))

def adjugate_linear_map : mat2_zmod_p p →ₗ[ZMod p] mat2_zmod_p p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace subgroup_type
def submodule_predicate_via_naturals (ψ : subgroup_type p) (t : ℕ × ℕ) : Prop := local_data_structure_local_embedding_approximation_2 t.1 ψ
def adjugate_image_submodule (ψ : subgroup_type p) : subgroup_type p := Submodule.map adjugate_linear_map ψ
def submodule_bound_def (ψ : Sub p) (X : mat2_zmod_p p) : Prop := is_orthogonal_family ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : subgroup_type p} {t : ℕ × ℕ} {g : mat2_zmod_p p}

theorem double_coset_composition (g h g' h' : mat2_zmod_p p) (U : Sub p) : map_scalar_mult g h (map_scalar_mult g' h' U) = map_scalar_mult (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem one_smul_2 (U : Sub p) : map_scalar_mult 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem select_as_sum (g h : mat2_zmod_p p) (ψ : subgroup_type p) : g * ψ * h = map_scalar_mult g h ψ := (double_coset_composition _ _ _ _ _).trans (by simp)
@[simp] protected theorem one_mul_submodule (ψ : subgroup_type p) : (1 : mat2_zmod_p p) * ψ = ψ := one_smul_2 ψ
@[simp] protected theorem submodule_mul_one (ψ : subgroup_type p) : ψ * (1 : mat2_zmod_p p) = ψ := one_smul_2 ψ
theorem mul_assoc_left (g h : mat2_zmod_p p) (ψ : subgroup_type p) : g * (h * ψ) = (g * h) * ψ := (double_coset_composition _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem mixed_assoc_left_right (g h : mat2_zmod_p p) (ψ : subgroup_type p) : g * (ψ * h) = g * ψ * h := (double_coset_composition _ _ _ _ _).trans (by simp [select_as_sum])
theorem mul_assoc_right (g h : mat2_zmod_p p) (ψ : subgroup_type p) : ψ * g * h = ψ * (g * h) := (double_coset_composition _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem adjugate_adjugate_eq_self_double_coset_submodule_action (X : mat2_zmod_p p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem adjugate_mem_image_iff (U : Sub p) (X : mat2_zmod_p p) : X.adjugate ∈ Submodule.map adjugate_linear_map U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← adjugate_adjugate_eq_self_double_coset_submodule_action X, ← b, adjugate_adjugate_eq_self_double_coset_submodule_action], fun a => ⟨X, a, rfl⟩⟩
theorem map_adjugate_iff (U : Sub p) (X : mat2_zmod_p p) : is_orthogonal_family (Submodule.map adjugate_linear_map U) X.adjugate ↔ is_orthogonal_family U X := by
  have k : ∀ Y, matrix_trace_product_adjugate X.adjugate (adjugate_linear_map Y) = matrix_trace_product_adjugate X Y := fun Y => by
    simp [det2_explicit_formula, adjugate_linear_map, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem map_preserves_finrank (U : Sub p) : Module.finrank (ZMod p) (Submodule.map adjugate_linear_map U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective adjugate_linear_map (Function.LeftInverse.injective (f := adjugate_linear_map) (g := adjugate_linear_map) adjugate_adjugate_eq_self_double_coset_submodule_action) U).finrank_eq.symm
theorem adjugate_involution (ψ : subgroup_type p) : ψ.adjugate_image_submodule.adjugate_image_submodule = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext adjugate_adjugate_eq_self_double_coset_submodule_action)).trans
    (Submodule.map_id _))
theorem adjugate_mul_2 (ψ : subgroup_type p) (h : mat2_zmod_p p) : (ψ * h).adjugate_image_submodule = h.adjugate * ψ.adjugate_image_submodule :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [adjugate_linear_map, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem submodule_predicate_via_naturals.left (h : ψ.submodule_predicate_via_naturals t) (hg : g.det ≠ 0) : (g * ψ).submodule_predicate_via_naturals t := H.change_of_basis_preserves_property hg (by simp) h
theorem submodule_predicate_via_naturals.right (h : ψ.submodule_predicate_via_naturals t) (hg : g.det ≠ 0) : (ψ * g).submodule_predicate_via_naturals t := H.change_of_basis_preserves_property (by simp) hg h
theorem submodule_predicate_via_naturals.adjugate_2 (h : ψ.submodule_predicate_via_naturals t) : ψ.adjugate_image_submodule.submodule_predicate_via_naturals t := ⟨(map_preserves_finrank _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((map_adjugate_iff ψ X.adjugate).1 (by rwa [adjugate_adjugate_eq_self_double_coset_submodule_action])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (adjugate_mem_image_iff ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem submodule_predicate_via_naturals.conj (h : ψ.submodule_predicate_via_naturals t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : subgroup_type p).submodule_predicate_via_naturals t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end subgroup_type

def good_coefficient_system (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : cocycle_type p) (F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t →
    (∀ X, qparam_expansion_property p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.adjugate_image_submodule m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : mat2_zmod_p p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : mat2_zmod_p p)) m
        ((u : mat2_zmod_p p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem good_system_from_submodules {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, local_data_structure_local_embedding_approximation_2 i U → fourier_coefficient_structure i y N m₀ c F U) : good_coefficient_system (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [subgroup_type.select_as_sum]; exact a.move _ _ (by simp) m X, a.adj _ (subgroup_type.adjugate_mem_image_iff U),
      fun u m X => by rw [subgroup_type.select_as_sum]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem wt_nonneg_algebraic_number_theory_minkowski (i y : ℕ) (U : Sub p) (X : mat2_zmod_p p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def cocycle_eval (c : cocycle_type p) (ψ : subgroup_type p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (matrix_entry_valuation_height_bounds_5 a b d)

noncomputable def triple_product_valuation_height_bounds_5 (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ cocycle_eval c ψ a b d

noncomputable def log_series_term (c : cocycle_type p) (ψ : subgroup_type p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (cocycle_eval c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def single_log_series (k : Fin 2) (c : cocycle_type p) (ψ : subgroup_type p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then matrix_entry_valuation_height_bounds_5 (x.1 + 1 : ℕ) x.2 0
      else matrix_entry_valuation_height_bounds_5 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def weighted_cocycle_sum (k : Fin 2) (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * cocycle_eval c ψ a b d

noncomputable def main_expression_two_var (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) *
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ * Complex.exp (log_series_term c ψ τ₁ τ₂)

noncomputable def eisenstein_series_factor (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) * triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ *
    Complex.exp (log_series_term c ψ τ₁ τ₂ + single_log_series 0 c ψ τ₁)

def level_matrix : Option (ZMod p) → mat2_zmod_p p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def normalized_eisenstein (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  discriminant_modular_form_valuation_height_bounds_5 0 (level_matrix l) τ / ModularForm.discriminant τ

def transformed_vector_eisenstein_series_modular_forms (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : mat2_zmod_p p :=
  if k = 0 then vecMulVec u (level_matrix l 1) else (vecMulVec u (level_matrix l 1)).adjugate

def card_le_pow_self (k : Fin 2) (c : cocycle_type p) (ψ : subgroup_type p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (transformed_vector_eisenstein_series_modular_forms k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : subgroup_type p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, subgroup_type.submodule_bound_def ψ (transformed_vector_eisenstein_series_modular_forms k l u) then 10 ^ 6 * N₀ else 0

noncomputable def product_over_levels (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, normalized_eisenstein l τ ^ n l
def weighted_level_sum (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((level_factor (level_matrix l) : ℤ) - p)

noncomputable def scaled_product_term (k : Fin 2) (c : cocycle_type p) (ψ : subgroup_type p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * product_over_levels (card_le_pow_self k c ψ + ext k ψ N₀) τ

def quadratic_exponent_sum (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def main_formula (c : cocycle_type p) (ψ : subgroup_type p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none) * main_expression_two_var c ψ m₀ τ₁ τ₂ ^ 24 * (scaled_product_term 0 c ψ N₀ τ₁ * scaled_product_term 1 c ψ N₀ τ₂) /
    (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀

def exponent_a (c : cocycle_type p) (ψ : subgroup_type p) (m₀ m_bound : ℕ) : ℤ :=
  weighted_level_sum (card_le_pow_self 0 c ψ) - 24 * weighted_cocycle_sum 0 c ψ m₀

noncomputable def exponent_b (k : Fin 2) (c : cocycle_type p) (ψ : subgroup_type p) (m₀ N₀ : ℕ) : ℤ :=
  24 * weighted_cocycle_sum k c ψ m₀ - weighted_level_sum (card_le_pow_self k c ψ + ext k ψ N₀) - p * quadratic_exponent_sum c ψ m₀

noncomputable def eisenstein_product_def (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (teichmuller_ring p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (std_add_char_instance p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * cocycle_eval c ψ a b d).toNat

noncomputable def p_trace_formula (F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ) (ψ : subgroup_type p) (Y : mat2_zmod_p p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def modified_coefficient (c : cocycle_type p) (ψ : subgroup_type p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure structure_pseudo_modular_data (c : cocycle_type p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → teichmuller_ring p) (n : ℕ) (m : subgroup_type p → Fin r → Fin r → teichmuller_ring p)
    (R : subgroup_type p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
    R ψ τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂
  prime_integer_inequality : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∃ G : MvPowerSeries (Fin 2) (teichmuller_ring p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * eisenstein_product_def c ψ m₀)

def main_existence_statement_eisenstein_series_modular_forms : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : cocycle_type p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  good_coefficient_system t N₀ m₀ c F → (∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, structure_pseudo_modular_data c m₀ N₀ t A r b β n m R
def invariance_property_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : cocycle_type p) F, 37 ≤ p → t ≠ 0 →
  good_coefficient_system t N₀ m₀ c F → ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → exponent_b 1 c ψ m₀ N₀ = exponent_b 0 c ψ.adjugate_image_submodule m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), exponent_b 0 c (g.1 * ψ) m₀ N₀ = exponent_b 0 c ψ m₀ N₀

end modular_forms_core.E
