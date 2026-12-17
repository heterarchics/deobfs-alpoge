import Proofs.scheme_derivation_covering
import Proofs.derivation_uniqueness
import Proofs.pushout_automorphism_lift
import Proofs.valuation_point_properties
import Proofs.galois_derivation_invariance
import Proofs.scheme_height_inequality
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open Module NumberField KaehlerDifferential smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal
open special_subvariety_dynamical_conjectures reduced_basis_valuation
namespace derivation_frame_lift
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : main_prop_structure) (hK : purely_transcendental E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E dual_algebraic_closure_Q)
    (_ : Algebra K Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E dual_algebraic_closure_Q Ω)
    (_ : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q Ω) (X : Frame dual_algebraic_closure_Q Ω), IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, choice_I2_lower_bound, choice_alpha_exponential_bound, _, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, _, choice_n0_cubic_bound, _, choice_divides_power_of_two, choice_K_times_bound_choice_cardinality_bounds_3, _, _, choice_triple_product_bound_choice_cardinality_bounds_2, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.derivation_uniqueness k.def_X k.toscheme_data_bundle E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_lower_bound, choice_n0_cubic_bound, choice_divides_power_of_two, choice_K_times_bound_choice_cardinality_bounds_3, choice_triple_product_bound_choice_cardinality_bounds_2, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem bounded_commutator_decomposition (k : main_prop_structure) (hK : purely_transcendental E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.scheme_prop_j_theorem k.toscheme_data_bundle
  have hR := Scheme.main_scheme_result k.def_X k.toscheme_data_bundle
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.galois_derivation_invariance k.def_X hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, is_wth_power_form d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional dual_algebraic_closure_Q (X.R w 0) := k.def_X.h_finite_dim_7 dual_algebraic_closure_Q Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank dual_algebraic_closure_Q (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have frame_derivative_formula : LinearIndependent dual_algebraic_closure_Q fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using frame_derivative_formula.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have h_set_eq_singleton : {φ | is_wth_power_form d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = genus_2 dual_algebraic_closure_Q Ω := by
      rw [← (hB 1).2.1, h1, h_set_eq_singleton, Scheme.scheme_main_theorem_implication.ideal_span_submodule_membership, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end derivation_frame_lift
theorem derivation_frame_lift : hypothesis_implies_basis_existence_result := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (derivation_frame_lift.bounded_commutator_decomposition k hK d1).1 m
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
