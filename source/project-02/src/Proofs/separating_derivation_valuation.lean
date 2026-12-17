import Proofs.coeff_derivative_map
import Proofs.valuation_ring_extension_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Polynomial smooth_proper_integral_curve
open scoped Polynomial.Bivariate

namespace coeff_derivative_map_separating
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

theorem local_ring_lift {p : K[X][Y]} (h : ∀ i j, (p.coeff i).coeff j ∈ R) :
    ∃ q : R[X][Y], q.map (mapRingHom R.subtype) = p := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ?_))
  exact ⟨⟨_, h i j⟩, rfl⟩

theorem aevalAeval_coe_compatibility {s : Set L} (x y : gen R s) (p : R[X][Y]) :
    ((aevalAeval x y p : gen R s) : L) = aevalAeval (x : L) (y : L) (p.map (mapRingHom R.subtype)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Subring.coe_add, hp, hq]
  | monomial n a =>
    rw [map_monomial, cone_val_prod_pow_eq, cone_val_prod_pow_eq, Subring.coe_mul, Subring.coe_pow]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
    | monomial n a => simp [algebra_map_R_to_gen_coe]

theorem adjoin_image_eq_top {s : Set L} (t : Set (gen R s)) (h : ∀ x : gen R s, x.1 ∈ s → x ∈ t) : Algebra.adjoin R t = ⊤ := by
  have : gen R s ≤ (Algebra.adjoin R t).toSubring.map (gen R s).subtype := gen_le_iff.2
    ⟨fun a ha => ⟨_, (Algebra.adjoin R t).algebraMap_mem ⟨a, ha⟩, rfl⟩,
      fun x hx => ⟨⟨x, mem_gen_of_mem_set hx⟩, Algebra.subset_adjoin (h _ hx), rfl⟩⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, e⟩ := this x.2
  rwa [← Subtype.ext e]

theorem unit_of_val_one {C : Subring L} {x : C} (h : is_unit_in_subring_valuation_ring_axioms C x.1) : IsUnit x :=
  .of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.1))

theorem val_poly_in_subring {s : Set L} {x y : L} (hx : x ∈ gen R s) (hy : y ∈ gen R s) {p : K[X][Y]}
    (h : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval x y p ∈ gen R s := by
  obtain ⟨q, rfl⟩ := local_ring_lift h
  rw [← aevalAeval_coe_compatibility ⟨x, hx⟩ ⟨y, hy⟩]
  exact Subtype.property _

theorem existence_of_separating_derivation {Q : Fin m → place_type_measure_minkowski_constructions K L} {c : reduction_problem_data K L m} (g : c.good_function_structure_probabilistic_independence_bounds R Q) (hG : ∀ p, c.val p = 0 ↔ c.G ∣ p)
    (ne : c.val (derivative c.G) ≠ 0) : ∃ δ : Derivation R (c.ring R) (c.ring R), derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧
      ∀ y : c.ring R, y.1 = c.φ → is_unit_in_subring_valuation_ring_axioms (c.ring R) ((δ y).1 / c.val (derivative c.G)) := by
  obtain ⟨G, gb_result⟩ := local_ring_lift fun i j => (g.coeff i j).1
  obtain ⟨h, algebra_extension_property_valuation_approximation_main⟩ := local_ring_lift fun i j => (g.coeff i j).2
  let x : c.ring R := ⟨c.φ, mem_gen_of_mem_set (by simp)⟩
  let y : c.ring R := ⟨c.z, mem_gen_of_mem_set (by simp)⟩
  let w : c.ring R := ⟨(c.val c.h)⁻¹, mem_gen_of_mem_set (by simp)⟩
  have v : ∀ p : R[X][Y], (aevalAeval x y p).1 = c.val (p.map (mapRingHom R.subtype)) := aevalAeval_coe_compatibility x y
  have inj : Function.Injective (mapRingHom R.subtype) := map_injective _ Subtype.val_injective
  obtain ⟨δ, h₁, h₂, h₃⟩ := existence_of_derivation_with_unit_condition x y w G h (fun p => by
      rw [Subtype.ext_iff, v, ← map_dvd_map _ inj (monic_of_injective inj (gb_result ▸ g.monic)), gb_result, ← hG]; rfl)
    (Subtype.ext (by rw [Subring.coe_mul, v, algebra_extension_property_valuation_approximation_main]; exact inv_mul_cancel₀ g.ne))
    (adjoin_image_eq_top _ (by rintro ⟨_, _⟩ (rfl | rfl | rfl) <;> simp [x, y, w])) (by
      obtain ⟨p, rfl | rfl | rfl, hp⟩ := g.nodal
      · exact ⟨_, .inl rfl, unit_of_val_one (by rwa [v, ← coeff_derivative_map_commutes_ring_hom, gb_result])⟩
      · exact ⟨_, .inr (.inl rfl), unit_of_val_one (by rwa [v, ← derivative_map, gb_result])⟩
      · refine ⟨_, .inr (.inr rfl), unit_of_val_one ?_⟩
        simp only [v, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, ← coeff_derivative_map_commutes_ring_hom, ← derivative_map, gb_result]
        exact hp)
  refine ⟨δ, h₁, h₂, fun y' e => ?_⟩
  rw [show y' = x from Subtype.ext e, h₃, Subring.coe_mul, v, v, ← derivative_map, gb_result, algebra_extension_property_valuation_approximation_main, mul_div_cancel_left₀ _ ne]
  exact ⟨g.ne, algebra_extension_property_valuation_approximation_main ▸ v h ▸ Subtype.property _, w.2⟩

theorem sum_log_terms_bounded (P : place_type_measure_minkowski_constructions K L) (a : K) : P.1 (algebraMap K L a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem not_all_valuations_bounded {Q : Fin m → place_type_measure_minkowski_constructions K L} {c : reduction_problem_data K L m} (g : c.good_function_structure_probabilistic_independence_bounds R Q) {j : Fin m} (h : c.log_val_sum_bound ≠ some j) :
    ¬ ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun H => by
  rcases g.off j h with e | e
  · exact e.not_ge (H _ (mem_gen_of_mem_set (by simp)))
  · have := H (c.val c.h)⁻¹ (mem_gen_of_mem_set (by simp))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using g.ne))] at this
    exact e.not_ge this

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem variable_index_exponent {Q : Fin m → place_type_measure_minkowski_constructions K L} {c : reduction_problem_data K L m} (g : c.good_function_structure_probabilistic_independence_bounds R Q) : ∃ a : c.ring R, a.1 = c.denominator_2 Q ∧ a ≠ 0 ∧
    Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
      ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1 := by
  rcases e : c.log_val_sum_bound with _ | j
  · refine ⟨1, by simp [reduction_problem_data.denominator_2, e], one_ne_zero, ?_, fun y => iff_of_true (by simp) fun j H => ?_⟩
    · have : Subsingleton (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) := by simp
      have : IsLocalization.Away (0 : R) (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) :=
        .mk _ (isUnit_of_subsingleton _) (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩) fun _ _ _ => ⟨1, by simp⟩
      exact .of_isLocalizationAway (0 : R)
    · exact (not_all_valuations_bounded g (by simp [e]) H).elim
  obtain ⟨-, on, hz⟩ := g.point j e
  have idempotent_commutes_with_a : c.denominator_2 Q = c.φ - algebraMap K L ((Q j).ev c.φ) := by simp [reduction_problem_data.denominator_2, e]
  have all : ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun z hz => (gen_le_iff (C := (Q j).1.valuationSubring.toSubring)).2
    ⟨fun a _ => sum_log_terms_bounded _ a, fun y hy => (on y hy).1⟩ hz
  let a : c.ring R := ⟨c.denominator_2 Q, idempotent_commutes_with_a ▸ sub_mem (mem_gen_of_mem_set (by simp)) (algebra_map_mem_gen (on _ (by simp)).2)⟩
  have a0 : c.denominator_2 Q ≠ 0 := fun z => g.tr (by rw [sub_eq_zero.1 (idempotent_commutes_with_a.symm.trans z)]; exact isAlgebraic_algebraMap _)
  have lt : ∀ y ∈ Ideal.span {a}, (Q j).1 y.1 < 1 := fun y hy => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' (all _ b.2)).trans_lt
      ((congrArg (Q j).1 idempotent_commutes_with_a).trans_lt ((Q j).valuation_sub_algebra_map_lt_one (on _ (by simp)).1))
  let π := Ideal.Quotient.mk (Ideal.span {a})
  let S : Subring L := ((π.comp (algebraMap R _)).range.comap π).map (c.ring R).subtype
  have mem : ∀ (y : c.ring R) (r : R), (y.1 - algebraMap K L r) / c.denominator_2 Q ∈ c.ring R → y.1 ∈ S := fun y r h =>
    ⟨y, ⟨r, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2
      ⟨⟨_, h⟩, Subtype.ext (div_mul_cancel₀ _ a0)⟩)).symm⟩, rfl⟩
  have out : ∀ y : c.ring R, y.1 ∈ S → ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := by
    rintro y ⟨y', ⟨r, hr⟩, e⟩
    exact ⟨r, Ideal.Quotient.eq.1 (Subtype.ext e ▸ hr.symm)⟩
  have cs : ∀ r ∈ R, algebraMap K L r ∈ S := fun r hr => mem ⟨_, algebra_map_mem_gen hr⟩ ⟨r, hr⟩ (by simp)
  have s₁ : c.φ ∈ S := mem ⟨_, mem_gen_of_mem_set (by simp)⟩ ⟨_, (on c.φ (by simp)).2⟩ (by simp [← idempotent_commutes_with_a, a0])
  have s₂ : c.z ∈ S := mem ⟨_, mem_gen_of_mem_set (by simp)⟩ ⟨_, (on c.z (by simp)).2⟩ hz
  have hm : c.val c.h ∈ c.ring R := val_poly_in_subring (mem_gen_of_mem_set (by simp)) (mem_gen_of_mem_set (by simp)) fun i j => (g.coeff i j).2
  have s₃ : (c.val c.h)⁻¹ ∈ S := by
    have hi : (c.val c.h)⁻¹ ∈ c.ring R := mem_gen_of_mem_set (by simp)
    obtain ⟨r, hr⟩ := out ⟨_, hm⟩ ((gen_le_iff (s := {c.φ, c.z})).2 ⟨cs, by rintro _ (rfl | rfl) <;> assumption⟩
      (val_poly_in_subring (mem_gen_of_mem_set (by simp)) (mem_gen_of_mem_set (by simp)) fun i j => (g.coeff i j).2))
    have e₁ := (Q j).val_X_multiplicative (all _ hm) (all _ hi)
    rw [mul_inv_cancel₀ g.ne, (Q j).valuation_residue_unique (a := 1) (by simp), (Q j).valuation_residue_unique (a := r) (lt _ hr)] at e₁
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hr
    have hb' : b.1 * c.denominator_2 Q = c.val c.h - algebraMap K L r := congrArg Subtype.val hb
    have e₂ := congrArg (algebraMap K L) e₁
    rw [map_one, map_mul] at e₂
    have hr' := (on (c.val c.h)⁻¹ (by simp)).2
    generalize (Q j).ev (c.val c.h)⁻¹ = r' at e₂ hr'
    refine mem ⟨_, hi⟩ ⟨_, hr'⟩ ?_
    convert neg_mem (mul_mem (mul_mem hi (algebra_map_mem_gen hr')) b.2) using 1
    have := g.ne
    field_simp
    linear_combination e₂ + algebraMap K L r' * hb'
  have surjectivity_alpha : ∀ y : c.ring R, ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := fun y =>
    out y (gen_le_iff.2 ⟨cs, by rintro _ (rfl | rfl | rfl) <;> assumption⟩ y.2)
  have zero : ∀ r : R, (Q j).1 (algebraMap K L r) < 1 → r = 0 := fun r h =>
    Subtype.ext (by_contra fun n => h.ne ((Q j).2.2 _ n))
  refine ⟨a, rfl, fun z => a0 (congrArg Subtype.val z), ?_, fun y => ⟨fun hy j' H => ?_, fun H => ?_⟩⟩
  · refine .of_equiv (AlgEquiv.ofBijective (Algebra.ofId R _)
      ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun y => ?_⟩)
    · exact zero r (lt _ (Ideal.Quotient.eq_zero_iff_mem.1 hr))
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr⟩ := surjectivity_alpha y
      exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩
  · obtain rfl : j = j' := by_contra fun n => not_all_valuations_bounded g (by simpa [e] using n) H
    exact lt y hy
  · obtain ⟨r, hr⟩ := surjectivity_alpha y
    have := (Q j).1.map_sub_lt (H j all) (lt _ hr)
    obtain rfl := zero r (by simpa [algebra_map_R_to_gen_coe] using this)
    simpa using hr

end coeff_derivative_map_separating

theorem main_implication_valuation_ring_axioms_5 (h : projective_model_theory_structure) : away_ring_indexed := by
  intro K L _ _ _ _ _ _ m Q R c g
  obtain ⟨h₁, h₂, -⟩ := h.linear_vars_excluding K L m Q R c g
  exact ⟨coeff_derivative_map_separating.existence_of_separating_derivation g h₁ h₂, coeff_derivative_map_separating.variable_index_exponent g⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
