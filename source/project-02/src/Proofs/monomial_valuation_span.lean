import Proofs.scheme_derivation_covering
import Proofs.differential_form_integrality
import Proofs.scheme_transcendental_derivative

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal TensorProduct

namespace trivial_eq
variable {E : Type} [Field E] [NumberField E] (C : smooth_proper_integral_curve E) {d : Derivation E C.field C.field} {t : C.field}

theorem bijective_scalar_multiplication (k : main_prop_structure) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • omega_tprod E m (D E _ t) :=
  have := (k.separating_polynomial_def E C.field (k.feasible_set_def E C).1.1).1 t ht
  (k.powers E C.field (k.feasible_set_def E C).1.1 t m ⟨ht, inferInstance⟩).1

theorem feasible_set_def (k : main_prop_structure) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) (φ : C.field) :
    (φ • omega_tprod E m (D E _ t) ∈ C.submodule_infimum_outside_set ∅ m ↔ is_wth_power_form d m φ) ∧ ∀ (v : AbsoluteValue E ℝ) (O : ValuationSubring E),
      (∀ a, a ∈ O ↔ v a ≤ 1) → (valuation_subring_condition_field_extension_valuation (φ • omega_tprod E m (D E _ t)) v ↔ cone_bound_implication_chain d O m φ) := by
  obtain ⟨d', -, h2, h3, -, h4⟩ := Scheme.differential_form_properties k.toscheme_data_bundle E C t ht
  obtain rfl : d = d' := Derivation.ext fun a => by
    rw [← Derivation.liftKaehlerDifferential_comp_D, h2 a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D, d1, smul_eq_mul, mul_one]
  refine ⟨h3 m φ, fun v O hO => ⟨fun h W hW => h4 m φ v h W fun a => (hW a).trans (hO a), fun h W hW => ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := h W fun a => (hW a).trans (hO a).symm
  exact ⟨c, hc, u, by rw [h2 u, smul_smul, Scheme.differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, div_eq_inv_mul]⟩

theorem span_range_smul_eq_iff (k : main_prop_structure) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) {n : ℕ} (s : Fin n → C.field) :
    Submodule.span E (.range fun j => s j • omega_tprod E m (D E _ t)) = C.submodule_infimum_outside_set ∅ m ↔
      ∀ φ, is_wth_power_form d m φ ↔ φ ∈ Submodule.span E (.range s) := by
  have hb := bijective_scalar_multiplication C k ht m
  have h : ∀ φ, φ • omega_tprod E m (D E _ t) ∈ Submodule.span E (.range fun j => s j • omega_tprod E m (D E _ t)) ↔
      φ ∈ Submodule.span E (.range s) := fun φ => by
    simp only [Submodule.mem_span_range_iff_exists_fun, ← smul_assoc, ← Finset.sum_smul]
    exact exists_congr fun a => hb.1.eq_iff
  rw [SetLike.ext_iff, hb.2.forall]
  exact forall_congr' fun φ => by rw [h, (feasible_set_def C k ht d1 m φ).1]; exact iff_comm

end trivial_eq
open trivial_eq

theorem trivial_eq : two_hypotheses_implies_height_equivalence_result := by
  intro k hb E _ _ C d t m h ht d1 _ hm
  refine ⟨fun hV n s γ γ' h1 h2 h3 h4 => hV n t s γ γ' ht h1.1 ((span_range_smul_eq_iff C k ht d1 m s).2 h1.2)
    (fun v => ⟨(h2 v).1, fun i σ hσ => (k.lindelof_match ..).trans_le ((h2 v).2 i σ hσ)⟩)
    (fun v => ⟨(h3 v).1, fun i => ((feasible_set_def C k ht d1 m _).2 v.1 _ ((hb E).1 v)).2 ((h3 v).2 i)⟩) h4,
    fun hV n t' s γ γ' ht' h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Scheme.scheme_main_result_scheme_theoretic_main_4 k.toscheme_data_bundle E C m t' t hm ht' ht
  have hs : ∀ a : Fin n → E, ∑ j, a j • (s j * c) = (∑ j, a j • s j) * c := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  refine hV n (fun j => s j * c) γ γ' ⟨h0.map' (LinearMap.mulRight E c)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ c0)), (span_range_smul_eq_iff C k ht d1 m _).1 ?_⟩
    (fun v => ⟨(h2 v).1, fun i σ hσ => ?_⟩) (fun v => ⟨(h3 v).1, fun i => ?_⟩) h4
  · simpa only [← (hc _).1] using h1
  · rw [hs, ← (hc _).2]
    exact (h2 v).2 i σ hσ
  · rw [hs, ← (feasible_set_def C k ht d1 m _).2 v.1 _ ((hb E).1 v), ← (hc _).1]
    exact (h3 v).2 i

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
