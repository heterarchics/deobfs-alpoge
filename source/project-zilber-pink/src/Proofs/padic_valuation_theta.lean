import Proofs.hensel_lifting_deformation
import Proofs.etale_ring_hom_props

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.structure_idempotent_commutation
open Matrix MvPolynomial matrix_degree_bounded IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (w : transcendental_witness p)

abbrev scaling_factor_existence (y : vec_2 D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : vec_2 D.n ℝ) : Prop := ∃ i, matrix_inverse_data w C i y ∧ w.V.valuation (aeval (scaling_factor_existence C y i) h) = 1
def triplet_structure (y : vec_2 D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds v (C.θ 3 y)
variable {C w}
theorem drop_first_variable_ring_hom (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem symplectic_conjugation_submatrix : residue w.V p = 0 := (residue_zero_iff_valuation_lt_one_etale_ring_hom _).1 w.lt
theorem unit_valuation_iff_aeval_eq_one {y : vec_2 D.n ℝ} {i : Fin (C.r 3)} (c : matrix_inverse_data w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (scaling_factor_existence C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : scaling_factor_existence C y i = fun j => scaling_factor_existence C y i i' * scaling_factor_existence C y i' j := funext fun j => by
    have := c'.2.1
    simp only [scaling_factor_existence]; field_simp
  have b : w.V.valuation (scaling_factor_existence C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, eval2_U_j_scaling hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem good_index_implies_submatrix_isomorphism {y : vec_2 D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : matrix_inverse_data w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (scaling_factor_existence C y i j) = w.V.valuation (scaling_factor_existence C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (scaling_factor_existence C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [scaling_factor_existence, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem coordinate_condition_implies_unit_variable {y : vec_2 D.n ℝ} {i : Fin (C.r 3)} (c : matrix_inverse_data w C i y) : U C w (X i) y := ⟨i, c, by simp [scaling_factor_existence, c.2.1]⟩
theorem global_condition_implies_relation {y : vec_2 D.n ℝ} (c : has_good_index w C y) : multiplicative_submultiplicative w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem triplet_structure.of_exists_and_bound {y : vec_2 D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : triplet_structure C y (scaling_factor_existence C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem triplet_structure.submatrix_2 {y : vec_2 D.n ℝ} {v v'} {c : ℂ} (h : triplet_structure C y v) (e : ∀ j, v j = c * v' j) : triplet_structure C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem triplet_structure.tag_of {y y' : vec_2 D.n ℝ} {v} (h : triplet_structure C y v) (h' : triplet_structure C y' v) : ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem triplet_structure.multiplicative_action_instance {y : vec_2 D.n ℝ} {v} (h : triplet_structure C y v) {γ} (g : γ ∈ D.tag_of 3) : triplet_structure C (multiplicative_action_instance γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem triplet_structure.fixed_element_existence {y y' : vec_2 D.n ℝ} {v v'} (h : triplet_structure C y v) (h' : triplet_structure C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.is_Galois_equivariant_pair τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (triplet_structure.submatrix_2 (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).tag_of h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem triplet_structure.bounded_div_instance {y : vec_2 D.n ℝ} {v} (h : triplet_structure C y v) (i j) : scaling_factor_existence C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [scaling_factor_existence, q, mul_div_mul_left _ _ n]
variable {s : CoefficientData} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem ring_hom_condition_decomposition {g : tale_data_structure C s K N} {x : g.R →+* ℂ} {y : vec_2 D.n ℝ} {E} (o : g.is_pull_family x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = scaling_factor_existence C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem ring_hom_implies_eigenvector {g : tale_data_structure C s K N} {x : g.R →+* ℂ} {y : vec_2 D.n ℝ} {E} (o : g.is_pull_family x y E) : triplet_structure C y fun j => x (g.f j) :=
  (funext (ring_hom_condition_decomposition o).2.2).symm ▸ triplet_structure.of_exists_and_bound (ring_hom_condition_decomposition o).1 (ring_hom_condition_decomposition o).2.1
theorem valuation_ring_hom_implies_coordinate_condition {g : tale_data_structure C s K N} {x : g.R →+* w.V} {y : vec_2 D.n ℝ} {E} (o : g.is_pull_family (w.V.subtype.comp x) y E) : matrix_inverse_data w C g.i y := by
  obtain ⟨hy, n, e⟩ := ring_hom_condition_decomposition o
  obtain ⟨T, hT, t⟩ := g.Z_F_family
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev mod_p_ring_hom (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem mk_eq_zero_iff_dvd {R : Type} [CommRing R] {r : R} : mod_p_ring_hom p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def mod_p_map (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((mod_p_ring_hom p S).comp x) fun r hr => mk_eq_zero_iff_dvd.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : refined_local_solution_data w C s 3} {i f} (c : total_variable_type a i f) {x y E} (o : a.is_pull_family x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (scaling_factor_existence C y i) h :=
  (int_matrix_cast_bounded_complex_field_properties (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def morphism_compatibility_structure (c a : refined_local_solution_data w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.is_pull_family x y E → ∃ E', a.is_pull_family (x.comp η) y E'
def dominates_via (a : refined_local_solution_data w C s 3) (g : tale_data_structure C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.is_pull_family x y E → ∃ E', g.is_pull_family (w.V.subtype.comp (x.comp j)) y E'
theorem dominates_via.restrict_upper {a : refined_local_solution_data w C s 3} {g : tale_data_structure C s K N} {j : g.R →+* a.R} (h : dominates_via a g j) : total_variable_type a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨valuation_ring_hom_implies_coordinate_condition o, (ring_hom_condition_decomposition o).2.2⟩
theorem morphism_compatibility_structure.restrict_upper {c a : refined_local_solution_data w C s 3} {η} (h : morphism_compatibility_structure c a η) {i f} (k : total_variable_type a i f) : total_variable_type c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem annihilator_is_zero {a : refined_local_solution_data w C s 3} {i f} (c : total_variable_type a i f) {x y E} (o : a.is_pull_family x y E) : triplet_structure C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ triplet_structure.of_exists_and_bound (c x y E o).1.1 (c x y E o).1.2.1
structure good_data_structure_padic_valuation_ring (𝒢 : Set (tale_data_structure C s K N)) (𝔱 : nat_le_mul_class D.n) (𝒜 : Set (refined_local_solution_data w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.is_pull_family x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  restrict_upper : ∀ a ∈ 𝒜, ∃ i f, total_variable_type a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, total_variable_type a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => mod_p_ring_hom p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => mod_p_ring_hom p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, has_good_index w C y → ∃ a ∈ 𝓕, ∃ x E, a.is_pull_family x y E
  neighborhood_property_conclusion : ∀ y, has_good_index w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, dominates_via a g j ∧ a.is_pull_family x y E
  p_prime_in_ring : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, matrix_inverse_data w C i y → matrix_inverse_data w C i y' → (∀ j, w.V.valuation (scaling_factor_existence C y i j - scaling_factor_existence C y' i j) < 1) → multiplicative_submultiplicative w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.is_pull_family x y E → b.is_pull_family x' y E' → ∃ c ∈ 𝒜, ∃ η η', morphism_compatibility_structure c a η ∧ morphism_compatibility_structure c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, dominates_via a g ι ∧ Lift a φ ∧ multiplier_structure D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.is_pull_family x y E → ∃ γ ∈ D.tag_of 3, ∃ E', a.is_pull_family (x.comp φ) (transpose_2 δ (multiplicative_action_instance γ y)) E'
  complement_mul_mu : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (tale_data_structure C s K N)} {𝔱 : nat_le_mul_class D.n} {𝒜 : Set (refined_local_solution_data w C s 3)} (A : good_data_structure_padic_valuation_ring 𝒢 𝔱 𝒜) {a : refined_local_solution_data w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem good_data_structure_padic_valuation_ring.bounded_vanishing_extends {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.is_pull_family x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := is_alg_closed_of w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), symplectic_conjugation_submatrix])
  obtain ⟨f, e, -⟩ := a.etale_and_subring
  obtain ⟨ψ, h⟩ := scaled_y0 e (ResidueField w.V) (mt mk_eq_zero_iff_dvd.1 n)
  obtain ⟨x, hx⟩ := A.complement_mul_mu a ha (ψ.comp (mod_p_ring_hom p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (drop_first_variable_ring_hom _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : total_variable_type a i f)
include c
theorem good_data_structure_padic_valuation_ring.one_2 : mod_p_ring_hom p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (mod_p_ring_hom p a.R), ← map_sub, mk_eq_zero_iff_dvd]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.bounded_vanishing_extends ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem good_data_structure_padic_valuation_ring.sub_2 {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.bounded_vanishing_extends ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem good_data_structure_padic_valuation_ring.witt_ideal {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.sub_2 ha c⟩
  obtain ⟨𝓕, block_extract_lower_right, proper_subgroup_existence, matrix_map_subtype⟩ := A.fin
  let J := fun (b : refined_local_solution_data w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, total_variable_type b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.restrict_upper b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.etale_and_subring
    obtain ⟨_, e', -⟩ := b.etale_and_subring
    refine ⟨i', f', c', mk_eq_zero_iff_dvd.1 ((int_matrix_cast_bounded_complex_field_properties _ _ _).trans (dim e e' (is_algebraic_transitive_algebraic_bounds_and_galois_orbit_estimates (A.eta a ha i f c)) (A.one_2 ha c) (fun k P hP z => ?_) hh
      ((int_matrix_cast_bounded_complex_field_properties _ _ _).symm.trans (mk_eq_zero_iff_dvd.2 d))))⟩
    exact (int_matrix_cast_bounded_complex_field_properties _ _ _).symm.trans (mk_eq_zero_iff_dvd.2 (A.sub_2 ha c fun u => n ⟨k, P, hP, ⟨i', f', c', mk_eq_zero_iff_dvd.1 ((int_matrix_cast_bounded_complex_field_properties _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear matrix_map_subtype
    induction 𝓕, proper_subgroup_existence using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans block_extract_lower_right)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, sum_problem_instance_parameters⟩ := (key b (block_extract_lower_right (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.p_prime_in_ring _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [scaling_factor_existence, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [scaling_factor_existence, c₂.2.1, sum_problem_instance_parameters]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := matrix_map_subtype y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (unit_valuation_iff_aeval_eq_one (c x y E o).1 hh).1 u
  rw [← val c o, drop_first_variable_ring_hom, d, map_mul, map_natCast, map_mul, symplectic_conjugation_submatrix, zero_mul] at this
  exact this rfl
theorem good_data_structure_padic_valuation_ring.span_implies {x y E} (o : a.is_pull_family x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (annihilator_is_zero c o').tag_of (v := fun j => σ (x (f j))) (by simpa only [e] using annihilator_is_zero c o)
  refine ((a.p_adic_norm_bound x y E o y).1 (global_condition_implies_relation (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem good_data_structure_padic_valuation_ring.dvd_lift_from_completion (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.bounded_vanishing_extends ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [drop_first_variable_ring_hom, q, map_mul, symplectic_conjugation_submatrix, zero_mul] at e
    exact e rfl
theorem good_data_structure_padic_valuation_ring.etale_and_subring {b : refined_local_solution_data w C s 3} (hb : b ∈ 𝒜) {η} (h : morphism_compatibility_structure b a η) : (mod_p_map p η).Etale := by
  obtain ⟨i, f, c⟩ := A.restrict_upper a ha
  refine etale_of_quotient_map _ (etale_subring_minimal (A.eta a ha i f c)) (etale_subring_minimal (A.eta b hb i _ (h.restrict_upper c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.one_2 ha c), ← int_matrix_cast_bounded_complex_field_properties] at e ⊢
  exact mk_eq_zero_iff_dvd.2 ((A.witt_ideal ha c hh).2 ((A.witt_ideal hb (h.restrict_upper c) hh).1 (int_matrix_cast_bounded_complex_field_properties η f Q ▸ mk_eq_zero_iff_dvd.1 e)))
theorem good_data_structure_padic_valuation_ring.mapped_G_satisfies_condition {b : refined_local_solution_data w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', morphism_compatibility_structure c a η ∧ morphism_compatibility_structure c b η' := by
  obtain ⟨i, f, c⟩ := A.restrict_upper a ha
  obtain ⟨i', f', c'⟩ := A.restrict_upper b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := is_alg_closed_of w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), symplectic_conjugation_submatrix])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, nat_log_eval⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => mod_p_ring_hom p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (mod_p_ring_hom p a.R (f j))) h = 0) := fun n h hh => by
    rw [← int_matrix_cast_bounded_complex_field_properties, ← int_matrix_cast_bounded_complex_field_properties ψ, ← int_matrix_cast_bounded_complex_field_properties, map_eq_zero_iff _ nat_log_eval, mk_eq_zero_iff_dvd, mk_eq_zero_iff_dvd, A.witt_ideal ha c hh, A.witt_ideal hb c' hh]
  have n : ψ (mod_p_ring_hom p a.R (f i')) ≠ 0 := by simpa [A.one_2 hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (is_algebraic_transitive_algebraic_bounds_and_galois_orbit_estimates (A.eta b hb i' f' c')) (fun j => (ψ (mod_p_ring_hom p a.R (f i')))⁻¹ * ψ (mod_p_ring_hom p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.one_2 hb c'), ← t _ (fun j => (ψ (mod_p_ring_hom p a.R (f i')))⁻¹ * ψ (mod_p_ring_hom p a.R (f j))) (inv_mul_cancel₀ n), eval2_U_j_scaling hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, etale_and_subring, -⟩ := a.etale_and_subring
  obtain ⟨_, et', -⟩ := b.etale_and_subring
  obtain ⟨χ, χ', r⟩ := pt_continuous_at_cd etale_and_subring et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.complement_mul_mu a ha (χ.comp (mod_p_ring_hom p a.R))
  obtain ⟨x', hx'⟩ := A.complement_mul_mu b hb (χ'.comp (mod_p_ring_hom p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.one_2 ha c, map_one]; exact one_ne_zero))
  have ch : matrix_inverse_data w C i' y := good_index_implies_submatrix_isomorphism ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (drop_first_variable_ring_hom _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', h_compat_residue⟩, -⟩, -⟩ := (b.p_adic_norm_bound x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (residue_zero_iff_valuation_lt_one_etale_ring_hom (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o h_compat_residue
theorem good_data_structure_padic_valuation_ring.map_submodule_by_linear (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) {b : refined_local_solution_data w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : total_variable_type a i f) (c' : total_variable_type b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (matrix_to_complex : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (nat_log_eval : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.mapped_G_satisfies_condition ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, y_inj⟩ := matrix_bilinear_form_injective (A.etale_and_subring ha hd v) (e.toRingHom.comp (mod_p_map p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact mk_eq_zero_iff_dvd.2 (nat_log_eval r (mk_eq_zero_iff_dvd.1 h))))
  have q' : ∀ r, mod_p_ring_hom p W (x r) = e.symm (ψ (mod_p_ring_hom p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (mod_p_ring_hom p a.R r)).symm
  obtain ⟨φ, etale_and_subring, amf_construction⟩ := a.etale_and_subring
  obtain ⟨ζ, ⟨integer_matrix_one, total_scale⟩, -⟩ := fixed_point_neighborhood_convergence p _ d.R (fun i => η (a.t i)) ⟨d.list_to_fin_function, d.exists_compl_x⟩ ⟨_, etale_composition_padic_valuation_ring etale_and_subring (A.etale_and_subring ha hd v), fun i => congrArg _ (amf_construction i)⟩
    W _ matrix_to_complex (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (mod_p_ring_hom p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (fixed_point_neighborhood_convergence p _ a.R a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring W _ matrix_to_complex (Ideal.mem_span_singleton_self _) ((mod_p_ring_hom p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun integer_matrix_one (η r)).trans (q' r).symm, total_scale⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => mk_eq_zero_iff_dvd.1 (etale_ring_hom_injective (A.etale_and_subring hb hd v') (y_inj (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun integer_matrix_one (η' r)).symm.trans (mk_eq_zero_iff_dvd.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((swap_sum_components.1 d.exists_compl_x).1 _ fun n => A.dvd_lift_from_completion hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.restrict_upper c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.restrict_upper c ξ y E o).2, (v.restrict_upper c ξ y E o).2, (v'.restrict_upper c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem trace_as_unit_matrix (y : vec_2 D.n ℝ) : transpose_2 (D := D) (D' := D) 1 y = y := by
  rw [transpose_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem gcd_variant_eq_1 (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (e : filtration_structure_module_map_teichmuller_2.p_adic_data_structure D C p)
    (complement_mul_mu : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    good_data_structure_padic_valuation_ring e.𝒢 e.𝔱 (e.𝒜 3) := by
  have matrix_compatibility_under_map : ∀ {c a : refined_local_solution_data e.w C e.s 3} {η g}, Over c a η g 1 → morphism_compatibility_structure c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', trace_as_unit_matrix y ▸ o'⟩
  have un : ∀ {h y}, submodule_extension_structure e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.shifted_set ⊤ D.y₀, submodule_extension_structure e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [int_to_rat_coe, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have shifted_finsupp_construction : ∀ y, has_good_index e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, dominates_via a g j ∧ a.is_pull_family x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.eq_on_X_from_aeq.2.2.2.block_to_move_alt p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.full_system_cond.neighborhood_property_conclusion g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.full_system_cond.all, fun a h => (e.full_system_cond.phi _ a h).1, fun a h => (e.full_system_cond.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.full_system_cond.eta _, e.full_system_cond.fin 1 (Nat.coprime_one_left p), shifted_finsupp_construction, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.M_of.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, complement_mul_mu⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.M_of.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.full_system_cond.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', matrix_compatibility_under_map v, matrix_compatibility_under_map v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.M_of.gamma_component_divisibility.2
  obtain ⟨a, ha, g, hg, j, x, E, e2_product_positive, on⟩ := shifted_finsupp_construction D.y₀ ⟨i, ch⟩
  haveI := (e.full_system_cond.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (mod_p_ring_hom p a.R), mk_eq_zero_iff_dvd])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := fixed_point_neighborhood_convergence p _ a.R a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring a.R _ a.exists_compl_x (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have p_lifts_to_ring : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (trace_as_unit_matrix y)).mpr hy⟩
  have hk : multiplier_structure D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.full_system_cond.can _ a ha φ x _ E p_lifts_to_ring on
    (e.full_system_cond.hs _ a ha φ 1 1 x E p_lifts_to_ring (Nat.coprime_one_left p) hk ((trace_as_unit_matrix _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.M_of.opaque_composition_claim
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (matrix_compatibility_under_map v x y E o).elim fun _ => e2_product_positive _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.full_system_cond.ord b hb φ' l' fl x y E o
  have : transpose_2 (D := D) (D' := D) (e.δ * map_int_to_rat γ.1) y = transpose_2 (D := D) (D' := D) e.δ (multiplicative_action_instance γ y) := by
    rw [transpose_2, transpose_2, multiplicative_action_instance, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end almost_complex_lattice_automorphic.p_adic_galois_framework.structure_idempotent_commutation
