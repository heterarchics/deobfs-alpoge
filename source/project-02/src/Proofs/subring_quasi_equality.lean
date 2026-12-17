import Proofs.separating_derivation_valuation
import Proofs.derivation_ring_hom_transfer

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_quasi_equality_stalk
open valuation_derivation_degree.V Polynomial smooth_proper_integral_curve
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

def quasi_equality_of_subrings (C O : Subring L) : Prop := C ≤ O ∧ ∀ x ∈ O, ∃ s ∈ C, is_unit_in_subring_valuation_ring_axioms O s ∧ s * x ∈ C

theorem quasi_equality_of_subrings.mono {C C' O : Subring L} (h : quasi_equality_of_subrings C O) (le : C ≤ C') (le' : C' ≤ O) : quasi_equality_of_subrings C' O :=
  ⟨le', fun x hx => let ⟨s, a, b, c⟩ := h.2 x hx; ⟨s, le a, b, le c⟩⟩

theorem vanishing_at_product {O : Subring L} {x y : L} (h : is_unit_in_subring_valuation_ring_axioms O x) (h' : is_unit_in_subring_valuation_ring_axioms O y) : is_unit_in_subring_valuation_ring_axioms O (x * y) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv x y ▸ mul_mem h.2.2 h'.2.2⟩

theorem denominator_inv {O : Subring L} {x : L} (h : is_unit_in_subring_valuation_ring_axioms O x) : is_unit_in_subring_valuation_ring_axioms O x⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, (inv_inv x).symm ▸ h.2.1⟩

theorem denominator_mono {O O' : Subring L} {x : L} (h : is_unit_in_subring_valuation_ring_axioms O x) (le : O ≤ O') : is_unit_in_subring_valuation_ring_axioms O' x :=
  ⟨h.1, le h.2.1, le h.2.2⟩

def delta_family (c : reduction_problem_data K L m) : reduction_problem_data K L 0 := ⟨c.φ, c.z, c.G, c.h, none⟩

theorem coefficient_zero_ring_extension {Q : Fin m → place_type_measure_minkowski_constructions K L} {c : reduction_problem_data K L m} (g : c.good_function_structure_probabilistic_independence_bounds R Q) {R' : Subring K} (le : R ≤ R') :
    (delta_family c).good_function_structure_probabilistic_independence_bounds R' Fin.elim0 :=
  ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨le (g.coeff i j).1, le (g.coeff i j).2⟩, g.ne,
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, denominator_mono b (gen_mono_x le subset_rfl)⟩, fun j => j.elim0, fun j => j.elim0⟩

theorem borel_step {t : Set L} {O : Subring L} (h : quasi_equality_of_subrings (gen R t) O) {x y z : L} (le : gen R {x, y, z} ≤ O) :
    ∃ s ∈ gen R t, is_unit_in_subring_valuation_ring_axioms O s ∧ ∀ C, gen R t ≤ C → s⁻¹ ∈ C → gen R {x, y, z} ≤ C := by
  obtain ⟨a, a₁, a₂, a₃⟩ := h.2 x (le (mem_gen_of_mem_set (by simp)))
  obtain ⟨b, b₁, b₂, b₃⟩ := h.2 y (le (mem_gen_of_mem_set (by simp)))
  obtain ⟨c, c₁, c₂, c₃⟩ := h.2 z (le (mem_gen_of_mem_set (by simp)))
  refine ⟨a * b * c, mul_mem (mul_mem a₁ b₁) c₁, vanishing_at_product (vanishing_at_product a₂ b₂) c₂, fun C hC hs =>
    gen_le_iff.2 ⟨(gen_le_iff.1 hC).1, ?_⟩⟩
  have := a₂.1
  have := b₂.1
  have := c₂.1
  rintro _ (rfl | rfl | rfl)
  · convert mul_mem hs (hC (mul_mem (mul_mem a₃ b₁) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₃) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₁) c₃)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp

theorem X_element_in_A {C : Subring L} {a x x' y p p' G G' : L} (ne : p' ≠ 0) (ha : a ∈ C) (k : a * y = x')
    (cr : x * p' = y * p) (v : is_unit_in_subring_valuation_ring_axioms C (x / G)) (v' : is_unit_in_subring_valuation_ring_axioms C (x' / G')) : p / G / (p' / G') ∈ C := by
  subst k
  convert mul_mem (mul_mem v.2.1 ha) v'.2.2 using 1
  obtain ⟨n₁, n₂⟩ := div_ne_zero_iff.1 v.1
  obtain ⟨n₃, n₄⟩ := div_ne_zero_iff.1 v'.1
  obtain ⟨h_iterate_g, h_iterate_le_3⟩ := mul_ne_zero_iff.1 n₃
  field_simp
  linear_combination -cr

theorem derivation_isomorphism_scalar_multiple {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] (f : B' ≃+* B)
    (hf : ∀ a, f (algebraMap A B' a) = algebraMap A B a) {δ : Derivation A B B} {δ' : Derivation A B' B'}
    (h₁ : derivation_is_jacobian δ) (h₁' : derivation_is_jacobian δ') (h₂' : derivation_formally_unramified δ') : ∃ a, ∀ x, f (δ' x) = a * δ (f x) := by
  obtain ⟨δ'', h_b1, -, k⟩ := map_3 (RingEquiv.refl A) f hf h₁' h₂'
  obtain ⟨a, rfl⟩ := (derivation_interpolation_data.extend_nnreal_function.jacobian_presentation A B).2 δ δ'' h₁ h_b1
  exact ⟨a, fun x => (k x).symm⟩

theorem derivation_proportionality {s : Set L} {δ : Derivation R (gen R s) (gen R s)} (h₁ : derivation_is_jacobian δ) (d : Derivation K L L)
    (x y : gen R s) : (δ x).1 * d y.1 = (δ y).1 * d x.1 :=
  derivation_commutation_under_ring_hom h₁ d (gen R s).subtype (fun a => d.map_algebraMap a.1) x y

theorem subring_eq_implies_iso {C C' : Subring L} (e : C = C') : ∃ f : C ≃+* C', ∀ x, (f x).1 = x.1 := by
  subst e
  exact ⟨.refl _, fun _ => rfl⟩

theorem ring_hom_lifting {s t : Set L} (e : gen R t = gen R s) {δ : Derivation R (gen R s) (gen R s)}
    {δ' : Derivation R (gen R t) (gen R t)} (h₁ : derivation_is_jacobian δ) (h₁' : derivation_is_jacobian δ') (h₂' : derivation_formally_unramified δ')
    (d : Derivation K L L) (x : gen R s) (x' : gen R t) :
    ∃ a ∈ gen R s, ∃ y, a * y = (δ' x').1 ∧ (δ x).1 * d x'.1 = y * d x.1 := by
  obtain ⟨f, hf⟩ := subring_eq_implies_iso e
  obtain ⟨a, ha⟩ := derivation_isomorphism_scalar_multiple f (fun a => Subtype.ext ((hf _).trans
    ((algebra_map_R_to_gen_coe a).trans (algebra_map_R_to_gen_coe a).symm))) h₁ h₁' h₂'
  refine ⟨a, a.2, δ (f x'), ?_, ?_⟩
  · rw [← hf (δ' x'), ha, Subring.coe_mul]
  · rw [← hf x']
    exact derivation_proportionality h₁ d x (f x')

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L]

theorem scaled_star_projection (free : integral_basis_base_change_valuation_ring_axioms_2) {c : reduction_problem_data K L 0} (g : c.good_function_structure_probabilistic_independence_bounds R Fin.elim0) {s : L} (hs : s ∈ c.ring R) (ne : s ≠ 0) :
    ∃ c' : reduction_problem_data K L 0, c'.good_function_structure_probabilistic_independence_bounds R Fin.elim0 ∧ c'.φ = c.φ ∧ c'.val (derivative c'.G) = c.val (derivative c.G) ∧
      ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := by
  obtain ⟨-, -, h₁, h₂, -⟩ := free K L 0 _ R c g
  obtain ⟨n, hn⟩ := (h₂ s).1 hs
  obtain ⟨p, -, hp, e⟩ := (h₁ _).1 hn
  let c' : reduction_problem_data K L 0 := { c with h := c.h * p }
  have v : c'.val c'.h = c.val c.h * (c.val c.h ^ n * s) := by rw [← e]; exact map_mul (aevalAeval c.φ c.z) _ _
  have h0 := g.ne
  have key : ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := fun C => by
    refine ⟨fun le => ?_, fun ⟨le, hi⟩ => gen_le_iff.2 ⟨(gen_le_iff.1 le).1, ?_⟩⟩
    · have le' : gen R {c.φ, c.z} ≤ C := (gen_mono_x le_rfl (by rintro _ (rfl | rfl) <;> simp [c'])).trans le
      have a : (c.val c.h * (c.val c.h ^ n * s))⁻¹ ∈ C := v ▸ le (mem_gen_of_mem_set (by simp))
      have b : c.val c.h ∈ C :=
        le' (coeff_derivative_map_separating.val_poly_in_subring (mem_gen_of_mem_set (by simp)) (mem_gen_of_mem_set (by simp)) fun i j => (g.coeff i j).2)
      refine ⟨gen_le_iff.2 ⟨(gen_le_iff.1 le).1, ?_⟩, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · exact le' (mem_gen_of_mem_set (by simp))
        · exact le' (mem_gen_of_mem_set (by simp))
        · convert mul_mem a (le' hn) using 1
          rw [SetLike.mem_coe]; congr! 1; field_simp
      · convert mul_mem a (pow_mem b (n + 1)) using 1
        field_simp
        ring
    · rintro _ (rfl | rfl | rfl)
      · exact le (mem_gen_of_mem_set (by simp [c']))
      · exact le (mem_gen_of_mem_set (by simp [c']))
      · have a : (c.val c.h)⁻¹ ∈ C := le (mem_gen_of_mem_set (by simp))
        rw [v, mul_inv, mul_inv, ← inv_pow]
        exact mul_mem a (mul_mem (pow_mem a n) hi)
  refine ⟨c', ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨(g.coeff i j).1, ?_⟩, by rw [v]; simp [h0, ne],
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, denominator_mono b ((key _).1 le_rfl).1⟩, fun j => j.elim0, fun j => j.elim0⟩,
    rfl, rfl, key⟩
  simp only [c', coeff_mul, finsetSum_coeff]
  exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (g.coeff _ _).2 (hp _ _)

theorem T_r_determine_point (ring : away_ring_indexed) {c c' : reduction_problem_data K L 0} (g : c.good_function_structure_probabilistic_independence_bounds R Fin.elim0) (g' : c'.good_function_structure_probabilistic_independence_bounds R Fin.elim0)
    (e : c'.ring R = c.ring R) (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ c.ring R := by
  obtain ⟨⟨δ, h₁, -, u⟩, -⟩ := ring K L 0 _ R c g
  obtain ⟨⟨δ', h₁', h₂', u'⟩, -⟩ := ring K L 0 _ R c' g'
  obtain ⟨a, ha, y, k, cr⟩ := ring_hom_lifting e h₁ h₁' h₂' d ⟨c.φ, mem_gen_of_mem_set (.inl rfl)⟩ ⟨c'.φ, mem_gen_of_mem_set (.inl rfl)⟩
  exact X_element_in_A ne ha k cr (u _ rfl) (denominator_mono (u' _ rfl) e.le)

theorem derivation_ratio_in_subring (free : integral_basis_base_change_valuation_ring_axioms_2) (ring : away_ring_indexed) {Q : Fin m → place_type_measure_minkowski_constructions K L} {c c' : reduction_problem_data K L m} {R' : Subring K}
    (g : c.good_function_structure_probabilistic_independence_bounds R Q) (g' : c'.good_function_structure_probabilistic_independence_bounds R' Q) {O : Subring L} (l : quasi_equality_of_subrings (c.ring R) O) (l' : quasi_equality_of_subrings (c'.ring R') O)
    (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ O := by
  let S := O.comap (algebraMap K L)
  have le : R ≤ S := (gen_le_iff.1 l.1).1
  have le' : R' ≤ S := (gen_le_iff.1 l'.1).1
  have p : quasi_equality_of_subrings ((delta_family c).ring S) O := l.mono (gen_mono_x le subset_rfl) (gen_le_iff.2 ⟨fun _ a => a, (gen_le_iff.1 l.1).2⟩)
  have p' : quasi_equality_of_subrings ((delta_family c').ring S) O :=
    l'.mono (gen_mono_x le' subset_rfl) (gen_le_iff.2 ⟨fun _ a => a, (gen_le_iff.1 l'.1).2⟩)
  obtain ⟨s, s₁, s₂, s₃⟩ := borel_step p p'.1
  obtain ⟨c₁, g₁, a₁, b₁, k₁⟩ := scaled_star_projection free (coefficient_zero_ring_extension g le) s₁ s₂.1
  have o₁ := (k₁ O).2 ⟨p.1, s₂.2.2⟩
  have i₁ := s₃ _ ((k₁ _).1 le_rfl).1 ((k₁ _).1 le_rfl).2
  obtain ⟨t, t₁, t₂, t₃⟩ := borel_step p' o₁
  obtain ⟨c₂, g₂, a₂, b₂, k₂⟩ := scaled_star_projection free g₁ (i₁ t₁) t₂.1
  obtain ⟨c₃, g₃, a₃, b₃, k₃⟩ := scaled_star_projection free (coefficient_zero_ring_extension g' le') t₁ t₂.1
  have e₂ := (k₂ _).1 le_rfl
  have e₃ := (k₃ _).1 le_rfl
  have := T_r_determine_point ring g₂ g₃ (le_antisymm ((k₃ _).2 ⟨i₁.trans e₂.1, e₂.2⟩) ((k₂ _).2 ⟨t₃ _ e₃.1 e₃.2, e₃.2⟩)) d
    (a₃ ▸ ne)
  rw [a₃, b₃, a₂, b₂, a₁, b₁] at this
  exact (k₂ O).2 ⟨o₁, t₂.2.2⟩ this

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_quasi_equality_stalk
