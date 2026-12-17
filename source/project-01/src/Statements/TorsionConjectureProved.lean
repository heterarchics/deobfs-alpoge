import Statements.TorsionConjecture
import Proofs.diophantine_approximation_bounds_2

namespace abelian_torsion_conjecture_equivalence

open Module

theorem hypersurfaces_identification :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.abelian_variety_computability.algebraic_closure_Q_abelian_variety_classification ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.abelian_variety_computability.intermediate_field_Q_abelian_variety_classification ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.abelian_variety_computability.spec_map_of_ring_hom_abelian_variety_classification ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.complex_torus_lattice.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.complex_torus_lattice.is_algebraic_conjugate ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.complex_torus_lattice.evaluation_continuity_factorization :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def model_to_generating_tuple {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.abelian_variety_computability.proper_integral_group_scheme F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def generating_tuple_to_model {F : Type} [Field F] (A : _root_.abelian_variety_computability.proper_integral_group_scheme F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, generating_tuple_to_model (model_to_generating_tuple A) = A) ∧
      ∀ A : _root_.abelian_variety_computability.proper_integral_group_scheme F, model_to_generating_tuple (generating_tuple_to_model A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.abelian_variety_computability.intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : _root_.abelian_variety_computability.proper_integral_group_scheme K),
  finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization ≤ g → _root_.complex_torus_lattice.bounded_torsion_count (_root_.complex_torus_lattice.bound g d) A

theorem torsion_iff_clause : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (generating_tuple_to_model A), fun h g d K _ A => h g d K (model_to_generating_tuple A)⟩

theorem clause_from_hypothesis (h : _root_.complex_torus_lattice.galois_automorphisms_alg_closure) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @complex_torus_lattice.feasible_set_def)) :=
  and_congr torsion_iff_clause Iff.rfl

theorem varieties_proved : TorsionConjecture.Statement :=
  iff.2 ⟨clause_from_hypothesis complex_torus_lattice.is_galois_extension_galois_ring_of_integers, complex_torus_lattice.feasible_set_def⟩

end abelian_torsion_conjecture_equivalence
