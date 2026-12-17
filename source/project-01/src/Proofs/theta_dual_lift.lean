module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_theta_torsion
open Matrix Complex

variable {g M : ℕ}

def dual_lift_to_int (a : bounded_by_iterate_transcendence_lift_instances g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem lift_to_zmod_roundtrip (hM : 0 < M) (a : bounded_by_iterate_transcendence_lift_instances g M) (j : Fin g ⊕ Fin g) :
    ((dual_lift_to_int a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [dual_lift_to_int]

theorem eq_sSup_level_set (hM : 0 < M) (a : bounded_by_iterate_transcendence_lift_instances g M) :
    (fun j => ((dual_lift_to_int a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (lift_to_zmod_roundtrip hM a)

theorem lift_diff_divisible_by_M_sq (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ dual_lift_to_int (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [lift_to_zmod_roundtrip hM]
  simp

theorem lift_add_mod_M_sq (hM : 0 < M) (a b : bounded_by_iterate_transcendence_lift_instances g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ dual_lift_to_int (a + b) j - (dual_lift_to_int a j + dual_lift_to_int b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [lift_to_zmod_roundtrip hM]

theorem additive_galois_character_theta_congruence_2 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    affine_transform τ (q + q') = affine_transform τ q + affine_transform τ q' := by
  unfold affine_transform
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem omega_linear (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    affine_transform τ (q - q') = affine_transform τ q - affine_transform τ q' := by
  unfold affine_transform
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem theta_negation (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    affine_transform τ (-q) = -affine_transform τ q := by
  unfold affine_transform
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem theta_congr_mod_M (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    star_analytic_gauge_data τ M (affine_transform τ (fun j => (a j : ℚ) / M) - affine_transform τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← omega_linear]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem congr_mod_M (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    dual_integer_weight_pair hM n = dual_integer_weight_pair hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [dual_integer_weight_pair, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem vanishes_on_multiples (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    dual_integer_weight_pair hM n = zero_cocycle hM := by
  rw [congr_mod_M hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [dual_integer_weight_pair, zero_cocycle, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem pairing_antisymmetric_dual_theta_torsion (a b : Fin g ⊕ Fin g → ℚ) : swap_properties a b = -swap_properties b a := by
  simp only [swap_properties, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem pairing_antisymmetry_div_M (a b : Fin g ⊕ Fin g → ℤ) :
    swap_properties (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -swap_properties (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [swap_properties, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem pairing_integer_valued_implies_integer (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, swap_properties v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [swap_properties] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [swap_properties] at hk
    push_cast
    linarith

theorem root_of_unity_lift_to_algebraic_closure [Algebra dual_algebraic_closure_Q ℂ] (q : ℚ) :
    ∃ ζ : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : dual_algebraic_closure_Q) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den dual_algebraic_closure_Q)
    (Polynomial.degree_cyclotomic_pos q.den dual_algebraic_closure_Q q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap dual_algebraic_closure_Q ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def lattice_from_period_matrix_abelian_variety_classification (g M : ℕ) : AddSubgroup (bounded_by_iterate_transcendence_lift_instances g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem torsion_iff_divisible_by_M (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ lattice_from_period_matrix_abelian_variety_classification g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra dual_algebraic_closure_Q ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra dual_algebraic_closure_Q E]
  {x : derivation_rank_kernel_structure g M → E}

def boltzmann_factor (hM : 0 < M) (x : derivation_rank_kernel_structure g M → E) (a : bounded_by_iterate_transcendence_lift_instances g M) : E :=
  x (dual_integer_weight_pair hM (dual_lift_to_int a))

theorem theta_factorization_at_base_point (hM : 0 < M) (hx : x (zero_cocycle hM) = 1) {z : Fin g → ℂ}
    (hθ : theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0) {ev : E →ₐ[dual_algebraic_closure_Q] ℂ} (h : theta_evaluation_condition τ x z ev) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) ≠ 0 ∧
      ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem uniqueness_of_composed_isomorphism {z₀ : Fin g → ℂ} {ring_hom_2 : E →ₐ[dual_algebraic_closure_Q] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ eval2_vanishing_specialized, theta_evaluation_condition τ x z eval2_vanishing_specialized → eval2_vanishing_specialized = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w))
    {s s' : E ≃ₐ[dual_algebraic_closure_Q] E} {p p' : Fin g → ℂ}
    (hs : theta_evaluation_condition τ x (z₀ + p) (ring_hom_2.comp (s : E →ₐ[dual_algebraic_closure_Q] E)))
    (hs' : theta_evaluation_condition τ x (z₀ + p') (ring_hom_2.comp (s' : E →ₐ[dual_algebraic_closure_Q] E))) (hp : star_analytic_gauge_data τ M (p - p')) : s = s' := by
  have h1 : theta_evaluation_condition τ x (z₀ + p') (ring_hom_2.comp (s : E →ₐ[dual_algebraic_closure_Q] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[dual_algebraic_closure_Q] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (ring_hom_2.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[dual_algebraic_closure_Q] E)

def torsion_automorphism (a : bounded_by_iterate_transcendence_lift_instances g M) : E ≃ₐ[dual_algebraic_closure_Q] E := t fun j => (dual_lift_to_int a j : ℚ) / M

theorem integer_shift_automorphism_compatibility (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
      theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t q : E →ₐ[dual_algebraic_closure_Q] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[dual_algebraic_closure_Q] ℂ} (h : theta_evaluation_condition τ x z ev) :
    theta_evaluation_condition τ x (z + affine_transform τ fun j => n j / M)
      (ev.comp (torsion_automorphism t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[dual_algebraic_closure_Q] E)) := by
  have h1 := ht (fun j => (dual_lift_to_int (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact theta_congr_mod_M hM τ (lift_diff_divisible_by_M_sq hM n)

theorem torsion_automorphism_multiplicative (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
      theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t q : E →ₐ[dual_algebraic_closure_Q] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ eval2_vanishing_specialized, theta_evaluation_condition τ x z eval2_vanishing_specialized → eval2_vanishing_specialized = ev)
    {z₀ : Fin g → ℂ} {ring_hom_2 : E →ₐ[dual_algebraic_closure_Q] ℂ} (h₀ : theta_evaluation_condition τ x z₀ ring_hom_2) (a b : bounded_by_iterate_transcendence_lift_instances g M) (y : E) :
    torsion_automorphism t (a + b) y = torsion_automorphism t a (torsion_automorphism t b y) := by
  set hermitian_bilinear_form_pure : Fin g ⊕ Fin g → ℚ := fun j => (dual_lift_to_int a j : ℚ) / M
  set field_hom_surjective_on_algebraic : Fin g ⊕ Fin g → ℚ := fun j => (dual_lift_to_int b j : ℚ) / M
  have key : torsion_automorphism t (a + b) = (torsion_automorphism t b).trans (torsion_automorphism t a) := by
    have h1 := ht field_hom_surjective_on_algebraic _ _ (ht hermitian_bilinear_form_pure z₀ ring_hom_2 h₀)
    have e : ring_hom_2.comp ((torsion_automorphism t b).trans (torsion_automorphism t a) : E →ₐ[dual_algebraic_closure_Q] E) =
        (ring_hom_2.comp (t hermitian_bilinear_form_pure : E →ₐ[dual_algebraic_closure_Q] E)).comp (t field_hom_surjective_on_algebraic : E →ₐ[dual_algebraic_closure_Q] E) := by
      ext y
      rfl
    refine uniqueness_of_composed_isomorphism huniq hper (ht (fun j => (dual_lift_to_int (a + b) j : ℚ) / M) z₀ ring_hom_2 h₀)
      (p' := affine_transform τ hermitian_bilinear_form_pure + affine_transform τ field_hom_surjective_on_algebraic) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : hermitian_bilinear_form_pure + field_hom_surjective_on_algebraic = fun j => ((dual_lift_to_int a j + dual_lift_to_int b j : ℤ) : ℚ) / M := by
      funext j
      simp only [hermitian_bilinear_form_pure, field_hom_surjective_on_algebraic, Pi.add_apply]
      push_cast
      ring
    rw [← additive_galois_character_theta_congruence_2, e2]
    exact theta_congr_mod_M hM τ (lift_add_mod_M_sq hM a b)
  rw [key]
  rfl

theorem multiplication_formula_with_root_of_unity (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ) (hx : x (zero_cocycle hM) = 1)
    (hθ : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
      theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t q : E →ₐ[dual_algebraic_closure_Q] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w))
    (hshift : theta_series_modular) {z₀ : Fin g → ℂ} {ring_hom_2 : E →ₐ[dual_algebraic_closure_Q] ℂ} (h₀ : theta_evaluation_condition τ x z₀ ring_hom_2)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : dual_algebraic_closure_Q), algebraMap dual_algebraic_closure_Q ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (dual_integer_weight_pair hM n') * torsion_automorphism t (fun j => (n' j : ZMod (M ^ 2))) (x (dual_integer_weight_pair hM n)) =
        algebraMap dual_algebraic_closure_Q E ζ * x (dual_integer_weight_pair hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = swap_properties (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := root_of_unity_lift_to_algebraic_closure q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := theta_factorization_at_base_point hM hx (hθ z₀) h₀
  have v₂ := theta_factorization_at_base_point hM hx (hθ _) (integer_shift_automorphism_compatibility t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply ring_hom_2.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (dual_integer_weight_pair hM n), v₁.2 (dual_integer_weight_pair hM n'), v₁.2 (dual_integer_weight_pair hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem nonvanishing_of_x (hM : 0 < M) (hx : x (zero_cocycle hM) = 1)
    (hθ : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0) (h_second_component_20 : DenseRange (affine_transform τ))
    (hcont : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (hsupp : ∀ c, ∃ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
      theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t q : E →ₐ[dual_algebraic_closure_Q] E)))
    {z₀ : Fin g → ℂ} {ring_hom_2 : E →ₐ[dual_algebraic_closure_Q] ℂ} (h₀ : theta_evaluation_condition τ x z₀ ring_hom_2) (c : derivation_rank_kernel_structure g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := h_second_component_20.exists_mem_open hU ⟨z₁ - z₀, by
    show theta_series_with_shift_gaussian_theta_transformations_3 M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := theta_factorization_at_base_point hM hx (hθ _) (ht q z₀ ring_hom_2 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem torsion_automorphism_fixed_point_iff (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ) (hx : x (zero_cocycle hM) = 1)
    (hθ : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
      theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t q : E →ₐ[dual_algebraic_closure_Q] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w))
    (hshift : theta_series_modular) {z₀ : Fin g → ℂ} {ring_hom_2 : E →ₐ[dual_algebraic_closure_Q] ℂ} (h₀ : theta_evaluation_condition τ x z₀ ring_hom_2)
    (kernel_nonzero : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    torsion_automorphism t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (dual_integer_weight_pair hM n)) = x (dual_integer_weight_pair hM n) ↔
      ∃ k : ℤ, swap_properties (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, fiber_product_construction, hq⟩ := multiplication_formula_with_root_of_unity t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [vanishes_on_multiples hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    congr_mod_M hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at fiber_product_construction
  rw [fiber_product_construction]
  have e1 : algebraMap dual_algebraic_closure_Q E ζ * x (dual_integer_weight_pair hM n) = x (dual_integer_weight_pair hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap dual_algebraic_closure_Q E ζ - 1) * x (dual_integer_weight_pair hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (kernel_nonzero _)
      exact (algebraMap dual_algebraic_closure_Q E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap dual_algebraic_closure_Q ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem existence_of_theta_character (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ) (hx : x (zero_cocycle hM) = 1)
    (hθ : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0) (hinj : Function.Injective (affine_transform τ)) (h_second_component_20 : DenseRange (affine_transform τ))
    (hcont : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (hsupp : ∀ c, ∃ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {ring_hom_2 : E →ₐ[dual_algebraic_closure_Q] ℂ} (h₀ : theta_evaluation_condition τ x z₀ ring_hom_2)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ eval2_vanishing_specialized, theta_evaluation_condition τ x z eval2_vanishing_specialized → eval2_vanishing_specialized = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → ∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
      theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t q : E →ₐ[dual_algebraic_closure_Q] E)))
    (hshift : theta_series_modular) : ∃ Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M), dual_pairing_structure τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have kernel_nonzero := nonvanishing_of_x t hM hx hθ h_second_component_20 hcont hsupp ht h₀
  have hfix := torsion_automorphism_fixed_point_iff t hM hτ hx hθ ht hper hshift h₀ kernel_nonzero
  have m_le_m_sq : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, boltzmann_factor hM x (fun j => (n j : ZMod (M ^ 2))) = x (dual_integer_weight_pair hM n) :=
    fun n => congrArg x (congr_mod_M hM fun j => m_le_m_sq.trans (lift_diff_divisible_by_M_sq hM n j))
  have log_height_division_bound : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, swap_properties (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v ratio_le_sum_cross j
    obtain ⟨k, hk⟩ := pairing_integer_valued_implies_integer _ ratio_le_sum_cross j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ lattice_from_period_matrix_abelian_variety_classification g M, ∀ j, (M : ℤ) ∣ dual_lift_to_int a j := fun a ha =>
    (torsion_iff_divisible_by_M hM _).1 (by rw [eq_sSup_level_set hM a]; exact ha)
  refine ⟨⟨torsion_automorphism t, lattice_from_period_matrix_abelian_variety_classification g M, boltzmann_factor hM x, torsion_automorphism_multiplicative t hM ht hper huniq h₀, ?_, fun m => kernel_nonzero _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => integer_shift_automorphism_compatibility t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (dual_lift_to_int a j : ℚ) / M) z₀ ring_hom_2 h₀
    have e : ring_hom_2.comp (t (fun j => (dual_lift_to_int a j : ℚ) / M) : E →ₐ[dual_algebraic_closure_Q] E) = ring_hom_2 := by
      ext y
      exact congrArg ring_hom_2 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ ring_hom_2 h₀ _).1 h1
    rw [sub_add_cancel_left, ← theta_negation] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (dual_lift_to_int a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : dual_lift_to_int a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← lift_to_zmod_roundtrip hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, fiber_product_construction, -⟩ :=
      multiplication_formula_with_root_of_unity t hM hτ hx hθ ht hper hshift h₀ (dual_lift_to_int m) (dual_lift_to_int m')
    rw [eq_sSup_level_set hM m'] at fiber_product_construction
    have zeta_nonneg : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (dual_integer_weight_pair hM (dual_lift_to_int (m + m'))) =
      ζ⁻¹ • (x (dual_integer_weight_pair hM (dual_lift_to_int m')) * torsion_automorphism t m' (x (dual_integer_weight_pair hM (dual_lift_to_int m))))
    rw [fiber_product_construction, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ zeta_nonneg, map_one, one_mul]
    exact congrArg x (congr_mod_M hM fun j => m_le_m_sq.trans (lift_add_mod_M_sq hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap dual_algebraic_closure_Q E 1 = x (dual_integer_weight_pair hM (dual_lift_to_int l))
    rw [vanishes_on_multiples hM (hrep l hl), hx, map_one]
  ·
    intro l hl h_l_bound
    have hl₁ : ∀ j, ∃ c, dual_lift_to_int l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, lift_to_zmod_roundtrip hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := log_height_division_bound u fun e => by
      have h1 := h_l_bound (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [pairing_antisymmetry_div_M] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← eq_sSup_level_set hM m]
    refine (torsion_iff_divisible_by_M hM _).2 (log_height_division_bound _ fun e => (hfix (dual_lift_to_int m) e).1 ?_)
    have h1 := hm _ ((torsion_iff_divisible_by_M hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (torsion_iff_divisible_by_M hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (torsion_iff_divisible_by_M hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show torsion_automorphism t _ (boltzmann_factor hM x _) = boltzmann_factor hM x _ ↔ _
    rw [hr n, hfix n l, pairing_antisymmetric_dual_theta_torsion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end dual_theta_torsion

open dual_theta_torsion in
public theorem dual_implication_chain_main_public_theorem : dual_chain_to_theta_existence := by
  intro h_intro_var_17 symplectic_faithful h_approximation_2 h_30 hTS
  unfold dual_theta_torsion torsion_implies_property_scheme even_level_induction_scheme
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, h_second_component_20, hinj, h_sum_elim_eq⟩ := h_intro_var_17 g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := symplectic_faithful g M hM τ hE hτ E x hx
  obtain ⟨z, ev, ratio_le_sum_cross, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have term_rgreiz := h_approximation_2 g M hM τ hE hτ E x hx
  choose t ht using h_30 g M hM τ hE hτ E x hx
  exact existence_of_theta_character t hM hτ.1 hx.2.1 hθ hinj h_second_component_20 (fun c => (h_sum_elim_eq c).1.continuous) (fun c => (h_sum_elim_eq c).2)
    (ratio_le_sum_cross ()) (fun z ev h => (term_rgreiz z ev h).1) (fun z ev h => (term_rgreiz z ev h).2.2.1) ht hTS

end bounded_height_framework_2.gaussian_theta_transformations.Dual
