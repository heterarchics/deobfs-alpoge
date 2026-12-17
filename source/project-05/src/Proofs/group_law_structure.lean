module
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure functor_structure (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  tree_truncation_data : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (tree_truncation_data R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → tree_truncation_data R →+ tree_truncation_data S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : tree_truncation_data R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : tree_truncation_data R), map f' (map f P) = map (f'.comp f) P
  chart_covering_bijection : Fin (r + 1) → Prop
  extended_graph_type : ∀ {R : Type} [CommRing R] [Algebra k R], tree_truncation_data R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  valuation_condition_equiv_invariance : ∀ {R : Type} [CommRing R] [Algebra k R] {P : tree_truncation_data R} {j x}, extended_graph_type P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  affine_open_contains_evaluation_range : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : tree_truncation_data R} {j x}, extended_graph_type P j x → chart_covering_bijection j
  existence_of_specialization_graded_lifts_homogeneous : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, chart_covering_bijection j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : tree_truncation_data R, extended_graph_type P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : tree_truncation_data R} {j x}, extended_graph_type P j x → extended_graph_type Q j x → P = Q
  shift_le_eq_smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : tree_truncation_data R} {i j x y}, extended_graph_type P j x → extended_graph_type P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : tree_truncation_data R} {i j x} {u : R}, chart_covering_bijection i → extended_graph_type P j x → u * x i = 1 →
    extended_graph_type P i (u • x)
  divisibility_condition_sigma_equiv : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : tree_truncation_data R} {j x},
    extended_graph_type P j x → extended_graph_type (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : tree_truncation_data L), ∃ j x, extended_graph_type P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : tree_truncation_data R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, extended_graph_type (map f P) j y) ↔ I.map f = ⊤

attribute [instance] functor_structure.group

namespace functor_structure
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)

def dual_number_subtraction_condition (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.tree_truncation_data (DualNumber R)),
    T.extended_graph_type P b (fun l => inl (x l) + inr (y l)) → T.extended_graph_type Q b (fun l => inl (x l)) →
    T.extended_graph_type (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def dual_number_addition_condition (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.tree_truncation_data (DualNumber R)),
    T.extended_graph_type P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.extended_graph_type Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.extended_graph_type (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def compatibility_condition_extension_data_boundedness {L : Type} [Field L] [Algebra k L] (P : T.tree_truncation_data L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.extended_graph_type P j ((x j)⁻¹ • x)
end functor_structure

def addition_law_exists : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : functor_structure ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.extended_graph_type (0 : T.tree_truncation_data k) o e → T.dual_number_addition_condition o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.dual_number_subtraction_condition o e c

def dual_number_derivation_lift_2 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : functor_structure ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.extended_graph_type (0 : T.tree_truncation_data k) o e → T.dual_number_addition_condition o e → T.dual_number_subtraction_condition o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.chart_covering_bijection b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def subtraction_law_exists : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : functor_structure ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.tree_truncation_data L) x y, T.compatibility_condition_extension_data_boundedness P x → T.compatibility_condition_extension_data_boundedness Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.compatibility_condition_extension_data_boundedness (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def elimination_data_jacobi_presentation : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ T : functor_structure ρ, (∀ j, T.chart_covering_bijection j) → ∃ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations ∧ ω.ring_like_structure_on_relation ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.tree_truncation_data L ≃+ G.pointed_stalk_hom L, ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x

def main_implication_3 : Prop := addition_law_exists → dual_number_derivation_lift_2 → subtraction_law_exists → elimination_data_jacobi_presentation

end valuation_height_bounds_4.derivation_height_main
