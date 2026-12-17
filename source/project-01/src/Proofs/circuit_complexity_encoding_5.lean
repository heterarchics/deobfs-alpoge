module

public import Proofs.low_rank_approximation
public import Proofs.poly_circuit_encoding
import Proofs.pushforward_norm_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma composition_preserves_circuit_complexity_encoding {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : depends_on_single_coord f) (hg : ∀ i, depends_on_single_coord (g · i)) :
    depends_on_single_coord fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma uniformly_expressible_family.self_application [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (bool_vec T → ι → F) → weight_data} (H : @uniformly_expressible_family Val.nil_list _ _ _ s α Φ) :
    uniformly_expressible_family s α Φ := uniformly_expressible_family.lift' (V := Val.nil_list) (fun t => Empty.elim t) H

lemma card_function_space (T : ℕ) (A : Type) [Fintype A] : card (bool_vec T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma sum_bound_function_space {D T m : ℕ} {A : Type} [Fintype A] {f : (bool_vec T → A → F) → weight_data}
    (hf : ∀ u, hermitian_norm D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, hermitian_norm D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact card_weighted_sum_bound (card_function_space T A).le hf

def equiv_sum_collapse (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma indicator_equality_product_under_equiv {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (is_unit_of_is_unit_submodule (a = b) : weight_data) = is_unit_of_is_unit_submodule ((equiv_sum_collapse X S S' a).1 = (equiv_sum_collapse X S S' b).1) *
      is_unit_of_is_unit_submodule ((equiv_sum_collapse X S S' a).2 = (equiv_sum_collapse X S S' b).2) := by
  rw [prop_to_field_indicator_mul, ← Prod.ext_iff, (equiv_sum_collapse X S S').apply_eq_iff_eq]

lemma equality_indicator_composition [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    expressible_by_small_shifted_circuit_single (card S) 0 fun x : bool_vec T → κ → F => is_unit_of_is_unit_submodule ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (uniformly_expressible_family.implies_loc (measurable_forall fun s : S => measurable_ternary_op (.G_base_variable (l s)) (.G_base_variable (r s)) (.G_base_variable (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prod_ite_eq_ite_all, funext_iff]

namespace rank_approximation_property
variable {dual_basis_structure_galois_valuation_descent : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → weight_data}

lemma pad_prefix (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ') (T' : Type) [Fintype T'] :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * is_unit_of_is_unit_submodule (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * is_unit_of_is_unit_submodule (a.2 = b.2) :=
  ((derivative_region (m := 0) (A := Unit) H (fun _ (a b : T') _ => is_unit_of_is_unit_submodule (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain) fun _ _ _ => by simpa using weight_valuation_le_one _).approx_eq_equiv (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma weighted_by_measure (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ') (r : Z' → Z) {M : Z' → weight_data} (hM : ∀ z, is_sign_type_value (M z)) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((derivative_region (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).poly_range_in_domain) fun z _ _ => by simpa using (hM z).bounded_z_le_R).approx_eq_equiv (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rank_approximation_property

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
