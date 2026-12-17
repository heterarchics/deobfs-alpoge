module

public import Proofs.domain_reindex_weight
public import Proofs.witt_conjugation_element

@[expose] public section

open Filter Finsupp
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

def differential_operator_module_map_teichmuller (G : cost_structure p m) : cost_structure p m :=
  G.map (multi_poly_index_map p m (2 * · + 1) - multi_poly_index_map p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • multi_poly_index_map p m (2 * ·))

theorem differential_operator_bot : differential_operator_module_map_teichmuller (⊥ : cost_structure p m) = ⊥ := by simp [differential_operator_module_map_teichmuller]

theorem differential_operator_sup (G G' : cost_structure p m) : differential_operator_module_map_teichmuller (G ⊔ G') = differential_operator_module_map_teichmuller G ⊔ differential_operator_module_map_teichmuller G' := by
  simp only [differential_operator_module_map_teichmuller, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def half_module_hom (y : localization_at_prime_derivation_existence_localization p m) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
  (Finsupp.lapply 0).smulRight (multi_poly_index_map p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (multi_poly_index_map p m (2 * ·) y)

theorem linear_map_from_element_apply (y v : localization_at_prime_derivation_existence_localization p m) : half_module_hom y v = v 0 • multi_poly_index_map p m (2 * · + 1) y + v 1 • multi_poly_index_map p m (2 * ·) y := rfl

theorem map_single_eq_eval (y : localization_at_prime_derivation_existence_localization p m) : (weighted_root_sum 0 0 1 (-1)).map (half_module_hom y) = differential_operator_module_map_teichmuller (span_of_images y) := by
  simp only [weighted_root_sum, differential_operator_module_map_teichmuller, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [linear_map_from_element_apply, sub_eq_add_neg]
  · simp [linear_map_from_element_apply, Nat.cast_smul_eq_nsmul]

theorem parity_condition_on_mapped (y : localization_at_prime_derivation_existence_localization p m) : orthogonal_idempotent_decomposition_unitary_approximation_setup (half_module_hom y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [linear_map_from_element_apply] using
      reindex_maps_support_bound (support_le_univ ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [linear_map_from_element_apply] using
      reindex_maps_support_bound (support_le_univ ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [linear_map_from_element_apply]

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

namespace equivariant_zeta_structure.SubmoduleExpression

theorem fg_implies_parity_condition {G : cost_structure p m} (hG : G.FG) : X.SubmoduleExpression (fun l => (l % 2 : ℕ)) (differential_operator_module_map_teichmuller G) := by
  have base : X.SubmoduleExpression (Finsupp.single (0 : ℕ) (1 : ℤ)) (weighted_root_sum 0 0 1 (-1)) :=
    weight_diagonalizable_of_aux ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.zeta_element_is_unit (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [differential_operator_bot] using app_bot
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, differential_operator_sup]
    exact (map_single_eq_eval y ▸ base.map (parity_condition_on_mapped y)).sup_2 ih

theorem halving_index {w : ℕ → ℤ} {G : cost_structure p m} (h : X.SubmoduleExpression w G) : X.SubmoduleExpression (fun l => w (l / 2)) (differential_operator_module_map_teichmuller G) := by
  have g₀ : orthogonal_idempotent_decomposition_unitary_approximation_setup (multi_poly_index_map p m (2 * ·)) w fun l => w (l / 2) := reindex_preserves_weight fun l => congrArg w (by omega)
  have g₁ : orthogonal_idempotent_decomposition_unitary_approximation_setup (multi_poly_index_map p m (2 * · + 1)) w fun l => w (l / 2) := reindex_preserves_weight fun l => congrArg w (by omega)
  exact (h.map (g₁.sub_2 g₀)).sup_2 (h.map (g₀.smul _))

theorem borel_step {G : cost_structure p m} (h : X.SubmoduleExpression Nat.cast G) :
    X.SubmoduleExpression Nat.cast (G.map (multi_poly_index_map p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.halving_index.add (fg_implies_parity_condition h.1)).map (w' := Nat.cast)
    (reindex_preserves_weight (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : multi_poly_index_map p m (fun l => l / 2 + l % 2) ∘ₗ multi_poly_index_map p m (2 * ·) = LinearMap.id := domain_reindex_inverse fun l => by omega
  have e₁ : multi_poly_index_map p m (fun l => l / 2 + l % 2) ∘ₗ multi_poly_index_map p m (2 * · + 1) = multi_poly_index_map p m (· + 1) := by
    rw [domain_reindex_comp]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [differential_operator_module_map_teichmuller, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end equivariant_zeta_structure.SubmoduleExpression
end entropy_decomposition_determinant.module_map_teichmuller
