module
public import Proofs.dual_valuation_props
public import Proofs.kaehler_differential_basis_2
public import Proofs.ring_hom_extension_2
public import Proofs.poly_zero_set_measure
public import Proofs.canonical_heights_scalar
public import Proofs.subalgebra_fraction_ring
public import Proofs.adjoin_fraction_ring

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open Module

namespace germ_adjoin_finite_dim

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem germ_eval_eq_morphism_eval (m : transcendence_basis_data_gaussian_theta_transformations L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : dual_min_weight σ φ x = m.embedding_weight_integral σ := by
  have hR := main_result_prop_c_implies_prop_d zero_set_of_nonzero_polynomial_has_measure_zero
  have key : ∀ m' : transcendence_basis_data_gaussian_theta_transformations L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.embedding_weight_integral σ = m.embedding_weight_integral σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, common_ring_bound, h_ring_eq, hc₂, h_ring_common, heq⟩ := common_ring_existence_holds g L F m m'
    rw [hR g L F m n hmn hc₁ common_ring_bound σ, hR g L F m' n' h_ring_eq hc₂ h_ring_common σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← common_ring_bound, ← h_ring_common, hφ, h₁]
  unfold dual_min_weight
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem adjoin_coords_finite_dimensional (m : transcendence_basis_data_gaussian_theta_transformations L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.fg_property
  have hL : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    haveI := m.isFractionRing
    have mem : ∀ r : m.ring, (r : F) ∈ IntermediateField.adjoin L (S : Set F) := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin L (S : Set F) (by rw [hS]; exact r.2)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) f
    exact div_mem (mem a) (mem b)
  have hE : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin L (S : Set F) := by rw [hL]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L (S : Set F) ≤ (IntermediateField.adjoin E (S : Set F)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hf
  have hfin := IntermediateField.finiteDimensional_adjoin (K := E) (S := (S : Set F))
    fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [hE] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem generating_set_exists_for_spanning {x : Fin g → F} (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have subalgebra_le_e : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have bound_le_t : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (subalgebra_le_e _) (bound_le_t i)

end germ_adjoin_finite_dim

open germ_adjoin_finite_dim in
public theorem main_result_162 : dual_prop_module_height_product := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, adjoin_coords_finite_dimensional m⟩,
    fun σ => germ_eval_eq_morphism_eval m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := generating_set_exists_for_spanning hx
  obtain ⟨m, co_intertwining, hcf⟩ := transcendence_basis_coefficient_realization_gaussian_theta_transformations_3 L F g S hS x φ
    (dual_kaehler_jacobian_transcendence.algebraic_independence_implies_transcendence_basis hx) hφ
  refine ⟨⟨m, hcf, co_intertwining⟩, fun σ c hc => ?_⟩
  rw [germ_eval_eq_morphism_eval m hcf co_intertwining σ, ← main_result_holds_2 g L F m c hc σ]
  refine germ_eval_eq_morphism_eval (m.smul c hc) ?_ co_intertwining σ
  simp [transcendence_basis_data_gaussian_theta_transformations.smul, hcf]

end bounded_height_framework_2.gaussian_theta_transformations.Dual
