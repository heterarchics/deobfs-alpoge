import Proofs.computable_ideal_isomorphism
import Proofs.computable_ring_existence

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

section
variable {X : Type} (T : X → X → Bool)

def filter_by_relation (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem filter_by_relation_properties (l : List X) : (filter_by_relation T l).Sublist l ∧ ((filter_by_relation T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ filter_by_relation T l ∨ ∃ y ∈ filter_by_relation T l, T x y = true := by
  induction l with
  | nil => simp [filter_by_relation]
  | cons a l ih =>
    have e : filter_by_relation T (a :: l) = bif (filter_by_relation T l).any (T a) then filter_by_relation T l else a :: filter_by_relation T l := rfl
    cases h : (filter_by_relation T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem computable_list_any {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd))
  refine (number_field_discriminant_height_bounds.prime_ideal_containment_set.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_cond c (.const true) (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem computable_filter_by_relation {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => filter_by_relation (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst).pair ((number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .fst)).pair .snd)
  have d := computable_list_any (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) k
  exact (number_field_discriminant_height_bounds.prime_ideal_containment_set.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_cond d k c) (.const [])).of_eq fun _ => rfl

end

open private affine_cover_data_matrix_quadratic_forms.reindex_T affine_cover_data_matrix_quadratic_forms.pullback_chart_iff from Proofs.birational_pullback_chart in
open CategoryTheory in
theorem cone_lift_structure.satisfaction_downward_closed {K : field_structure_def} {x : constraint_data_type} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (h : cone_lift_structure x B) (i : isomorphic_divisor_classes A B) :
    cone_lift_structure x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : main_structure_unitary_approximation_setup A, (φ P).additive_spec_hom_left_component = P.additive_spec_hom_left_component ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, affine_cover_data_matrix_quadratic_forms.reindex_T c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c f _ y).2 ?_⟩
    have : P.additive_spec_hom_left_component = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end matrix_quadratic_forms_2
