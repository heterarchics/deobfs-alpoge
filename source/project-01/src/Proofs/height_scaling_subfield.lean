module
public import Proofs.cross_ratio_height_forms
public import Proofs.nondegenerate_form_lift
public import Proofs.cross_ratio_equivalence
public import Proofs.spectrum_conjecture_chain
public import Proofs.hilbert_irreducibility_chain
public import Proofs.bounded_degree_family

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def infinite_places_and_embeddings : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def valuation_product_formula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def log_height_scales_by_finrank_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def log_height_decomposition : Prop := infinite_places_and_embeddings → valuation_product_formula → log_height_scales_by_finrank_height_conjectures_and_cross_ratio

def polynomial_subfield_lifting : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : coprime_homogeneous_pair F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : coprime_homogeneous_pair E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def coercion_compat_lift : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : coprime_homogeneous_pair F δ) (h : coprime_homogeneous_pair E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.has_degenerate_orbit x ↔ f.has_degenerate_orbit (fun i => (x i : F))

def boundedness_transfer_under_scalar_extension_height_conjectures_and_cross_ratio_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : coprime_homogeneous_pair F δ) (h : coprime_homogeneous_pair E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.has_degenerate_orbit ![t, 1] → t ∈ E) → ∀ B, h.bounded_degenerate_points B → f.bounded_degenerate_points B

def projectivization_field_extension_coe : Prop := coercion_compat_lift → nondegenerate_scalar_invariance → boundedness_transfer_under_scalar_extension_height_conjectures_and_cross_ratio_2

def adjoin_root_descent_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (c : F)
    (h : coprime_homogeneous_pair (IntermediateField.adjoin ℚ {t : F | f.has_degenerate_orbit ![t, 1]}) δ),
    minimal_size_form f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.sub_equiv_mapped_inductive

def implication_chain_root_equivalence : Prop := coercion_compat_lift → existence_of_equiv_transform → log_height_scales_by_finrank_height_conjectures_and_cross_ratio → adjoin_root_descent_property

def main_implication_chain_three_sieve_bilinear_intersection_axioms : Prop :=
  equiv_preserves_height_conjectures_and_cross_ratio_3 → reduction_to_good_form_conjecture → coefficient_integrality_property_height_conjectures_and_cross_ratio → polynomial_subfield_lifting → boundedness_transfer_under_scalar_extension_height_conjectures_and_cross_ratio_2 → adjoin_root_descent_property → reduction_map_structure

end bounded_height_framework_2.height_conjectures_and_cross_ratio
