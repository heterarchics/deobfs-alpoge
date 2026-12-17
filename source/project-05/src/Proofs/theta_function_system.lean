import Proofs.abc_bounded_height_conjecture
import Proofs.height_product_formula
import Proofs.lattice_dual_pairing
import Proofs.chart_cover_morphism
import Proofs.effective_degree_bounds
import Proofs.log_height_product_bound
import Proofs.modular_polarization

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Height

def bounded_log_height (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure abelian_data (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : phase_space_pair (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  symmetric_implies : valid_kahler_potential Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = cast_integer_to_real_pair l
  exponent : ∀ l, map (k • cast_integer_to_real_pair l) = 0
  conjugate : ∀ σ : Γ, ∃ F, oscillatory_integrand_class Ω 1 F ∧
    (∀ l, map l = 0 → gauss_kernel_twist 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (gauss_sum_shifted Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities
          (U a) (U b))

namespace abelian_data

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : abelian_data g k C Γ)

def is_theta_function (F : phase_space_pair (Fin g) → ℂ) : Prop :=
  oscillatory_integrand_class X.Ω 1 F ∧ ∀ l, X.map l = 0 → gauss_kernel_twist 1 (16 • l) F = F

def conjugation_compatibility_theta_galois_modular (σ : Γ) (F F' : phase_space_pair (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def torsion_theta_value (b : pair_of_fin_functions (Fin g) (16 * k)) : phase_space_pair (Fin g) → ℂ :=
  if lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b) then gauss_kernel_twist 1 (scale_lattice_point b)
    (gauss_sum_shifted X.Ω) else 0

structure bounded_orbit_point (M B : ℕ) (ω : ℂ) : Prop where
  low : bounded_log_height B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure algebraic_and_bounded_theta (M B : ℕ) (F : phase_space_pair (Fin g) → ℂ) : Prop where
  instance_construction_discriminant_height_main : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → bounded_log_height B (F x)

structure theta_system {ι : Type} (ψ : ι → phase_space_pair (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.is_theta_function (ψ i)
  symmetry_of_relation_under_sigma : ∀ σ i, X.conjugation_compatibility_theta_galois_modular σ (ψ i) (ψ i)
  y_bound_implies_integral : ∀ b, X.torsion_theta_value b ∈ Submodule.span ℂ (Set.range ψ)

structure entropy_axioms_full {ι : Type} [Fintype ι] (ψ : ι → phase_space_pair (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : theta_structure_matrix_quadratic_forms f Λ
  mem_iff : ∀ a, shifted_momentum X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (shifted_momentum X.Ω a) = c • fun i => ψ i (16 • a)

end abelian_data

def abelian_var_structure.is_abelelian_condition {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k : ℕ}
    (F : abelian_var_structure A e g)
    (X : abelian_data g k (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) (fixing_subgroup_galois_scheme_definitions (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ shifted_momentum X.Ω a)) ∧
    ∀ σ P, (X.action σ P).to_left_component = CategoryTheory.CategoryStruct.comp
      (spec_map_of_ring_hom_galois_scheme_definitions (σ.1 : ℂ →+* ℂ)) P.to_left_component

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open diophantine_approximation_height_bounds bounded_height_framework.height_bounds_product_formula in
private theorem logHeight_one_le_iff_height_le {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem exists_compositum_number_field {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem bounded_log_height.geodesic_point_bound (h : bounded_log_height B z) (h' : bounded_log_height B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := exists_compositum_number_field i j
  rw [logHeight_one_le_iff_height_le] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    logHeight_one_le_iff_height_le.2 ((bounded_height_framework.height_bounds_product_formula.height_preserved_under_ring_hom_height_bounds_transfer φ x).trans_le hx),
    logHeight_one_le_iff_height_le.2 ((bounded_height_framework.height_bounds_product_formula.height_preserved_under_ring_hom_height_bounds_transfer ψ y).trans_le hy)⟩

theorem bounded_log_height.mono (h : bounded_log_height B z) (hB : B ≤ B') : bounded_log_height B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem bounded_log_height.map (h : bounded_log_height B z) (σ : RingAut ℂ) : bounded_log_height B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem bounded_log_height.extension_is_algebraic (h : bounded_log_height B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem bounded_log_height.log_height_bound_by_growth {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : bounded_log_height B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := exists_compositum_number_field i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [logHeight_one_le_iff_height_le] at hy ⊢
  rwa [← bounded_height_framework.height_bounds_product_formula.height_preserved_under_ring_hom_height_bounds_transfer φ, hxy, bounded_height_framework.height_bounds_product_formula.height_preserved_under_ring_hom_height_bounds_transfer]

theorem bounded_log_height.mul (h : bounded_log_height B z) (h' : bounded_log_height B' w) : bounded_log_height (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.geodesic_point_bound h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem bounded_log_height.add (h : bounded_log_height B z) (h' : bounded_log_height B' w) : bounded_log_height (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.geodesic_point_bound h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem predicate_self_bounded (t : ℕ) : bounded_log_height t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    logHeight_one_le_iff_height_le.2 (bounded_height_framework.height_bounds_product_formula.height_nat_le_mul_log2 t)⟩

theorem bounded_log_height.finset_prod_x {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, bounded_log_height B (z j)) : bounded_log_height (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem bounded_log_height.finsum_x {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, bounded_log_height B (z j)) :
    bounded_log_height (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using predicate_self_bounded 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem bounded_log_height.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    bounded_log_height B (ω j))
    (h' : ∀ j, bounded_log_height B' (z j)) : bounded_log_height (filtration_product_bound_instance B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : bounded_log_height (B * B + B') (ω j ^ i * z j) := by
    have p := bounded_log_height.finset_prod_x (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (bounded_log_height.finsum_x term).mono ?_
  rw [filtration_product_bound_instance]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem vector_logHeight_bound {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, bounded_log_height B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := homogeneous_vanishing_height.logHeight_product_bound (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).log_height_bound_by_growth

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A A' : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem abelian_var_structure.period_matrix_relation (F : abelian_var_structure A e g) (F' : abelian_var_structure A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : frobenius_energy_measure g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem complex_structure_property.em_equals_one_below_neg_R {P : Matrix (Fin g) (frobenius_energy_measure g) ℂ} {j : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ}
    (p : complex_structure_property P j)
    {c : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem abelian_var_structure.torsion_finite_order (F : abelian_var_structure A e g) (N : ℕ+) (m : frobenius_energy_measure g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (points_over_algebra.points_map_galois_scheme_definitions A e rfl : admissible_prime_spectrum A →+ _) :=
    base_change_map_injective (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem isomorphism_criterion.isogeny_from_kernel_and_action (h : isomorphism_criterion) (F : abelian_var_structure A e g) (F' : abelian_var_structure A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : intermediate_field_degree_as_set_function K) (P : admissible_prime_spectrum A) (P' : admissible_prime_spectrum A') z w,
      IsOfFinAddOrder P → points_over_algebra.points_map_galois_scheme_definitions A e rfl P = F.exp z →
      points_over_algebra.points_map_galois_scheme_definitions A' e rfl P' = F'.exp (T z) →
        points_over_algebra.points_map_galois_scheme_definitions A e rfl (s • P) = F.exp w →
        points_over_algebra.points_map_galois_scheme_definitions A' e rfl (s • P') = F'.exp (T w)) :
    isomorphic_modules_with_compatible_map A A' := by
  obtain ⟨a, ha⟩ := F.period_matrix_relation F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.period_matrix_relation F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.period_complex.em_equals_one_below_neg_R ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (equivalence_via_complex_matrix F.period_complex F'.period_complex).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.torsion_relation_gives_compatible_map F' linear
  have value : ∀ q, points_over_algebra.points_map_galois_scheme_definitions A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (points_over_algebra.points_map_galois_scheme_definitions A' e rfl : admissible_prime_spectrum A' →+ _) :=
    base_change_map_injective (hensel_lift_transcendence.extract_abelian_variety_from_morphism A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (abelian_var_structure.law_equivalence_via_torsion_action hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.frobenius_action s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.torsion_finite_order N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem scheme_section_compatibility {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : eval_rational_function P (f ⁻¹ᵁ U) (f.app U s) = eval_rational_function (P ≫ f) U s := by
  unfold eval_rational_function
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : chart_data_matrix_quadratic_forms Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def chart_data_matrix_quadratic_forms.reindex_T : chart_data_matrix_quadratic_forms X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  chosen_section_at_j_is_one j := by rw [c.chosen_section_at_j_is_one, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [scheme_section_compatibility, scheme_section_compatibility, scheme_section_compatibility]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [scheme_section_compatibility]
    exact hp R e (P ≫ f.hom) hP

theorem chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.reindex_T f).lifts_to_affine P x ↔ c.lifts_to_affine (P ≫ f.hom.left) x := by
  simp only [chart_data_matrix_quadratic_forms.lifts_to_affine, chart_data_matrix_quadratic_forms.reindex_T, scheme_section_compatibility]
  rfl

end

omit [NumberField K] in
theorem bounded_chart_characterization.membership_sub_abelian_group {H : ℕ} {p : K → Prop} (h : bounded_chart_characterization H p A')
    (i : isomorphic_modules_with_compatible_map A A') :
    bounded_chart_characterization H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : admissible_prime_spectrum A, (φ P).to_left_component = P.to_left_component ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.reindex_T f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.pulled_back_cover_equivalence, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.pulled_back_cover_equivalence f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.to_monoid_hom ≫ f.inv), (c.pulled_back_cover_equivalence f _ y).2 ?_⟩
    have : P.to_left_component = ((P.to_monoid_hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A A' : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_data g k C Γ}
  {ψ : ι → phase_space_pair (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem abelian_data.entropy_axioms_full.tor (h : X.entropy_axioms_full ψ f Λ)
    (instance_construction_discriminant_height_main : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      analytic_theta_conditions e Λ f := by
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => galois_automorphisms_alg_closure.algebraic_element_in_image_of_e e
    (instance_construction_discriminant_height_main i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem abelian_data.entropy_axioms_full.preserved_under_relation (h : X.entropy_axioms_full ψ f Λ) (s : X.theta_system ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : phase_space_pair (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      ring_aut_scalar_relation f σ.1 (shifted_momentum X.Ω a) (shifted_momentum X.Ω a') := by
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (shifted_momentum X.Ω (n • b')) (shifted_momentum X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.symmetry_of_relation_under_sigma σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem abelian_data.entropy_axioms_full.existence_of_witness_matrix_quadratic_forms (h : X.entropy_axioms_full ψ f Λ) (s : X.theta_system ψ)
    (tor : analytic_theta_conditions e Λ f) (σ : Γ) :
    ∃ φ, ring_aut_compatible_with_phi (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨γ, hγ⟩ := two_embeddings_differ_by_automorphism e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine hensel_lift_transcendence.exists_additive_map tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.preserved_under_relation s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.preserved_under_relation s n₀ ha ha', h.preserved_under_relation s n₀ hb hb', h.preserved_under_relation s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem exists_tate_curve_reduced [Fintype ι] (frames : main_conjecture_statement_matrix_quadratic_forms_6) (linear : isomorphism_criterion)
    {F : abelian_var_structure A e g}
    {X : abelian_data g k _ _} (cover : F.is_abelelian_condition X) {ψ : ι → phase_space_pair (Fin g) →
      ℂ} {f Λ} (s : X.theta_system ψ) (h : X.entropy_axioms_full ψ f Λ)
    (instance_construction_discriminant_height_main : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : proper_integral_group_obj K) (c : chart_data_matrix_quadratic_forms A'.X ι), isomorphic_modules_with_compatible_map A A' ∧
      (∀ y : ι → algebraic_closure_Q_galois_scheme_definitions, (e ∘ y = fun i => ψ i 0) →
        c.lifts_to_affine (0 : admissible_prime_spectrum A').to_left_component y) ∧
      ∀ y : ι → algebraic_closure_Q_galois_scheme_definitions, (∃ P : admissible_prime_spectrum A', c.lifts_to_affine P.to_left_component y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) instance_construction_discriminant_height_main
  obtain ⟨B, c, u, hu⟩ := tor.main_existence_with_galois_condition K fun σ hσ =>
    h.existence_of_witness_matrix_quadratic_forms s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : topological_krull_dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_equals_index_count tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.continuous_equiv_from_sections tor (w := F'.exp) ⟨F'.schematization_data.1, F'.schematization_data.2, F'.schematization_data.3, F'.schematization_data.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (shifted_momentum X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → algebraic_closure_Q_galois_scheme_definitions) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : height_one_spectrum_adic B, c.G_property_transference_main_8 Q.to_left_component y ∧ additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function c (algebraMap K algebraic_closure_Q_galois_scheme_definitions) e (P := (u z).to_monoid_hom)
      ((hu.co z).chart_data_scalar_equiv.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, additive_monoid_hom_to_obj.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.choose_integral_root, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.isogeny_from_kernel_and_action F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := extend_ring_aut_to_complex e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_action_proportionality (g := γ) hσ (hQ'.trans ha') _).2 (h.preserved_under_relation s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (points_over_algebra.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change spec_map_of_ring_hom_galois_scheme_definitions (σ : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_galois_scheme_definitions e ≫ Q.to_left_component = spec_map_of_ring_hom_galois_scheme_definitions e ≫ spec_map_of_ring_hom_galois_scheme_definitions
      (γ.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ Q.to_left_component
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (spec_map_of_ring_hom_galois_scheme_definitions · ≫ Q.to_left_component) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      evaluation_map_injective_galois_evaluation_ideal B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).chart_data_scalar_equiv.1 (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end matrix_quadratic_forms

end
