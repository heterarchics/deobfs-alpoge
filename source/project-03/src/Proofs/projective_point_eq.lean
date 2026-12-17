import Mathlib

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.main_implication_framework
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def pair_to_fin2 (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev tree_truncation_data (a : R) (φ : R →+* F) : Type := ((pair_to_fin2 a).map φ).Point
def sieve_parameter_conditions (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : tree_truncation_data a φ} {P' Q' : tree_truncation_data a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem point_eq_iff_proportional {u v : Fin 3 → F} (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) : (⟦u⟧ : PointClass F) = ⟦v⟧ ↔ sieve_parameter_conditions u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 boolean_component_weight
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem point_nonzero_and_equation {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((pair_to_fin2 a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem congruence_one_map_shift (hΔ : IsUnit (pair_to_fin2 a).Δ) (e : (pair_to_fin2 a).Equation z) (ne : ρ ∘ z ≠ 0) : ∃ P : tree_truncation_data a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((pair_to_fin2 a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def special_point (a : R) (φ : R →+* F) : tree_truncation_data a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, pair_to_fin2])⟩
theorem special_point_ne_zero : special_point a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem special_point_self_add : special_point a φ + special_point a φ = -special_point a φ := Point.ext (by
  change (⟦((pair_to_fin2 a).map φ).add _ _⟧ : PointClass F) = ⟦((pair_to_fin2 a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, pair_to_fin2])

def approximable_by_witness (P : tree_truncation_data a φ) (P' : tree_truncation_data a ρ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem approximable_by_witness.int_neg_primrec : approximable_by_witness P P' → approximable_by_witness (-P) (-P') := fun ⟨z, h, h'⟩ => ⟨(pair_to_fin2 a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem same_point_implies_proportional (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : sieve_parameter_conditions y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (point_eq_iff_proportional (point_nonzero_and_equation h).1 (point_nonzero_and_equation h').1).1 (h.symm.trans h') i j)
theorem approximable_by_witness.corresponding_points_add_ne : approximable_by_witness P P' → approximable_by_witness Q Q' → P' ≠ Q' → approximable_by_witness (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(pair_to_fin2 a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((point_eq_iff_proportional (point_nonzero_and_equation h').1 (point_nonzero_and_equation e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (same_point_implies_proportional hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem approximable_by_witness.shift (h : approximable_by_witness P P') : approximable_by_witness (P + special_point a φ) (P' + special_point a ρ) := by
  have o : approximable_by_witness (special_point a φ) (special_point a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (special_point a ρ) with e | rfl
  · exact h.corresponding_points_add_ne hφ o e
  have := (h.corresponding_points_add_ne hφ o.int_neg_primrec fun q => special_point_ne_zero (add_eq_left.1 (special_point_self_add.trans q.symm))).corresponding_points_add_ne hφ o.int_neg_primrec (by
      simpa using special_point_ne_zero)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, special_point_self_add, special_point_self_add, neg_neg, neg_neg] at this
theorem approximable_by_witness.add (h : approximable_by_witness P P') (h' : approximable_by_witness Q Q') : approximable_by_witness (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.corresponding_points_add_ne hφ h' e
  have := ((h.corresponding_points_add_ne hφ (h'.shift hφ) (by simpa using special_point_ne_zero)).shift hφ).shift hφ
  simpa only [add_assoc, special_point_self_add, neg_add_cancel, add_zero] using this

def solution_point_data (r : Ideal R) (P : tree_truncation_data a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (pair_to_fin2 a).Δ) [r.IsPrime]
include hΔ
theorem lift_to_residue_field (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : tree_truncation_data a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  congruence_one_map_shift hΔ ((map_equation _ hφ z).1 (point_nonzero_and_equation h).2) fun q => m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem solution_point_data.sub_2 : solution_point_data r P → solution_point_data r Q → solution_point_data r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := lift_to_residue_field hφ hΔ h m
  obtain ⟨_, e'⟩ := lift_to_residue_field hφ hΔ e n
  obtain ⟨v, p, q⟩ := approximable_by_witness.add hφ ⟨y, h, h'⟩ (approximable_by_witness.int_neg_primrec ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (point_nonzero_and_equation q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem of_target (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := lift_to_residue_field hφ hΔ h m
  obtain ⟨v, p, q⟩ := approximable_by_witness.add hφ ⟨y, h, h'⟩ (approximable_by_witness.int_neg_primrec ⟨z, e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end bounded_height_framework.gaussian_theta_transformations.main_implication_framework
