module

public import Proofs.reindex_support_linear_map
public import Proofs.witt_conjugation_wedge

@[expose] public section

open Filter Finsupp
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

def differential_operator_module_map_teichmuller (G : cost_structure p m) : cost_structure p m :=
  G.map (reindex_2 p m (2 * · + 1) - reindex_2 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • reindex_2 p m (2 * ·))

theorem sup_is_homomorphism (G G' : cost_structure p m) : differential_operator_module_map_teichmuller (G ⊔ G') = differential_operator_module_map_teichmuller G ⊔ differential_operator_module_map_teichmuller G' := by
  simp only [differential_operator_module_map_teichmuller, Submodule.map_sup, sup_sup_sup_comm]

private theorem reindex_in_set {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : finsupp_zmod_p_pow p m) :
    reindex_2 p m r y ∈ supported_submodule_module_map_teichmuller p m S :=
  mem_support_iff_vanishes_outside.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def linear_map_def (y : finsupp_zmod_p_pow p m) : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] finsupp_zmod_p_pow p m :=
  (Finsupp.lapply 0).smulRight (reindex_2 p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (reindex_2 p m (2 * ·) y)

theorem linear_map_eval (y v : finsupp_zmod_p_pow p m) :
    linear_map_def y v = v 0 • reindex_2 p m (2 * · + 1) y + v 1 • reindex_2 p m (2 * ·) y := rfl

theorem matrix_map_eq_module_map_teichmuller (y : finsupp_zmod_p_pow p m) : (build_lattice_element 0 0 1 (-1)).map (linear_map_def y) = differential_operator_module_map_teichmuller (q0_pow_2b_minus_1 y) := by
  simp only [build_lattice_element, differential_operator_module_map_teichmuller, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [linear_map_eval, Finsupp.single_apply, sub_eq_add_neg]

theorem parity_decomposition (y : finsupp_zmod_p_pow p m) :
    weight_preserving (linear_map_def y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [linear_map_eval, Finsupp.single_apply] <;>
    exact reindex_in_set (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

namespace equivariant_zeta_structure.SubmoduleExpression

theorem mod_two {G : cost_structure p m} (hG : G.FG) : X.SubmoduleExpression (fun l => (l % 2 : ℕ)) (differential_operator_module_map_teichmuller G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (SubmoduleExpression.k_condition_implies_w_condition (B := build_lattice_element 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.wedge_single_property (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (parity_decomposition y)
    rwa [matrix_map_eq_module_map_teichmuller] at this
  | sup _ _ _ _ h h' => rw [sup_is_homomorphism]; exact h.sup_2 h'

theorem halve_weight {w : ℕ → ℤ} {G : cost_structure p m} (h : X.SubmoduleExpression w G) :
    X.SubmoduleExpression (fun l => w (l / 2)) (differential_operator_module_map_teichmuller G) := by
  unfold differential_operator_module_map_teichmuller
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → weight_preserving (reindex_2 p m r) w fun l => w (l / 2) :=
    fun r hr => reindexing_map_conjugates_coefficients fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).comp_2 (g _ fun _ => by omega))).sup_2
    (h.map ((g _ fun _ => by omega).smul _))

theorem nat_cast_shift {G : cost_structure p m} (h : X.SubmoduleExpression Nat.cast G) :
    X.SubmoduleExpression Nat.cast
      (G.map (reindex_2 p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((mod_two (X := X) h.1).add (halve_weight h)).map
    (reindexing_map_conjugates_coefficients (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : reindex_2 p m (fun l => l / 2 + l % 2) ∘ₗ reindex_2 p m (2 * ·) = LinearMap.id :=
    shift_map_left_inverse fun l => by omega
  have e' : reindex_2 p m (fun l => l / 2 + l % 2) ∘ₗ reindex_2 p m (2 * · + 1) = reindex_2 p m (· + 1) := by
    rw [shift_map_composition_module_map_teichmuller]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [differential_operator_module_map_teichmuller, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end equivariant_zeta_structure.SubmoduleExpression
end entropy_decomposition_determinant.module_map_teichmuller
