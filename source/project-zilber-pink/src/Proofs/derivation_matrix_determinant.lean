import Mathlib
import Proofs.valuation_subring_frobenius

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data

theorem derivation_finite_sum_linearity {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem derivation_extension_in_basis {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have existence_of_differentiable_determinant_function : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have cubic_diophantine_bound_for_helper_fn : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [derivation_finite_sum_linearity, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 cubic_diophantine_bound_for_helper_fn
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 cubic_diophantine_bound_for_helper_fn
    | exact Module.eq_zero_of_forall_dual_eq_zero F cubic_diophantine_bound_for_helper_fn
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ existence_of_differentiable_determinant_function
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have g_inverse_lipschitz : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, g_inverse_lipschitz, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def block_matrix_construction_derivations_valuations_frobenius {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def elementary_matrix_construction {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def row_cons_matrix {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem block_matrix_determinant_derivations_valuations_frobenius {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (block_matrix_construction_derivations_valuations_frobenius y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, block_matrix_construction_derivations_valuations_frobenius y v P i.succ 0 = 0 := by intro i; simp [block_matrix_construction_derivations_valuations_frobenius]
  have hs : (block_matrix_construction_derivations_valuations_frobenius y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [block_matrix_construction_derivations_valuations_frobenius, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [block_matrix_construction_derivations_valuations_frobenius]

theorem det_of_special_matrix_eq_scalar {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (elementary_matrix_construction q w).det = q := by
  have h0 : ∀ j : Fin n, elementary_matrix_construction q w 0 j.succ = 0 := by intro j; simp [elementary_matrix_construction]
  have hs : (elementary_matrix_construction q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [elementary_matrix_construction, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [elementary_matrix_construction]

theorem matrix_product_decomposition {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    row_cons_matrix u' c = row_cons_matrix u c * elementary_matrix_construction q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [row_cons_matrix, elementary_matrix_construction, hu]
  · simp [row_cons_matrix, elementary_matrix_construction]

theorem derivation_matrix_factorization {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = row_cons_matrix (fun i => D i (Z 0)) c *
      block_matrix_construction_derivations_valuations_frobenius (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [row_cons_matrix, block_matrix_construction_derivations_valuations_frobenius]
  · simp only [row_cons_matrix, block_matrix_construction_derivations_valuations_frobenius, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [one_point_weighted_sum_probabilistic_independence_bounds b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem wronskian_determinant_transformation {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have log_height_nonneg_2 : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => derivation_extension_in_basis φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (row_cons_matrix (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s h_z_nonneg hs
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self h_z_nonneg, mul_one]
    rw [derivation_matrix_factorization φ d D c hc Z s one_point_weighted_sum_probabilistic_independence_bounds, Matrix.det_mul, block_matrix_determinant_derivations_valuations_frobenius, RingHom.map_det]
    rfl
  have imaginary_part_det := key Y t log_height_nonneg_2 ht
  rw [h1, Matrix.det_one] at imaginary_part_det
  by_cases h_y_zero_2 : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [h_y_zero_2])
    rw [hz, h_y_zero_2]; simp
  · have h_y_prime_eq_box_sum : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self log_height_nonneg_2, mul_one]
    have h_key_2 := key Y' t' h_y_zero_2 ht'
    have hGK : row_cons_matrix (fun i => D i (Y' 0)) c =
        row_cons_matrix (fun i => D i (Y 0)) c * elementary_matrix_construction (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply matrix_product_decomposition
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [h_y_prime_eq_box_sum, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, det_of_special_matrix_eq_scalar] at h_key_2
    rw [h_key_2, h_y_prime_eq_box_sum]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * imaginary_part_det

theorem evaluation_injective_derivations_valuations_frobenius_2 (T : structure_equiv_lift) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra kernel_nonzero
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  have hl : LinearIndepOn algebraic_closure_Q_in_C id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff algebraic_closure_Q_in_C).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem graded_component_preserved_under_alg_equiv (T : structure_equiv_lift) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R} (hP : rho_structure s g Φ) {j : ℕ} {f : T.R}
    (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.mapped_G_satisfies_condition g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem ratio_of_graded_elements_in_range (T : structure_equiv_lift) {j : ℕ} {p q : T.R} (hp : T.cyclic_vector_property_cartan_subalgebra_spectral j p) (hq : T.cyclic_vector_property_cartan_subalgebra_spectral j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.range_characterization_of_embedding _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem ext_commutes_with (T : structure_equiv_lift) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [structure_equiv_lift.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem ext_commutes_with_division (T : structure_equiv_lift) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, ext_commutes_with, ext_commutes_with]

theorem alg_equiv_ext_commutes_with (T : structure_equiv_lift) (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := ext_commutes_with T _ f

theorem alg_equiv_ext_commutes_with_division (T : structure_equiv_lift) (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := ext_commutes_with_division T _ p q

theorem twisting_ring_equiv_scales_graded_element (T : structure_equiv_lift) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : algebraic_closure_Q_in_C}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : Ψ f = algebraMap algebraic_closure_Q_in_C T.R (a ^ j) * f := by
  apply evaluation_injective_derivations_valuations_frobenius_2 T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem twisting_ring_equiv_fixes_range (T : structure_equiv_lift) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : algebraic_closure_Q_in_C}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.range_characterization_of_embedding y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have kernel_nonzero : T.ι (algebraMap algebraic_closure_Q_in_C T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap algebraic_closure_Q_in_C T.R).injective]
    exact pow_ne_zero _ ha0
  rw [ext_commutes_with_division, twisting_ring_equiv_scales_graded_element T Ψ hΨ ha hp, twisting_ring_equiv_scales_graded_element T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ kernel_nonzero]

theorem wronskian_transformation_under_alg_equiv (T : structure_equiv_lift) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R} {a : algebraic_closure_Q_in_C} (hC : T.galois_invariance_graded_algebra_evaluation_complex)
    (hP : rho_structure s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.atom_2 t) = small_nats_distinct_mod_p_private T a * T.atom_2 t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.mapped_G_satisfies_condition g s x, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [ext_commutes_with_division, ext_commutes_with_division, ext_commutes_with_division]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, norm_inv_two_complex_le_one, hc3⟩ := hC g⁻¹
  have hfix := twisting_ring_equiv_fixes_range T Ψ hΨ ha
  have h_in_field_range : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, ext_commutes_with_division]
    exact ratio_of_graded_elements_in_range T (norm_inv_two_complex_le_one j p hp) (norm_inv_two_complex_le_one j q hq)
  have hvol : T.atom_2 t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.atom_2 t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (h_in_field_range b)]
  rw [hcomp, ← hvol]
  simp only [structure_equiv_lift.atom_2]
  rw [map_mul (T.ext Ψ), ext_commutes_with, hfix _ (RingHom.mem_range_self T.φ _),
    twisting_ring_equiv_scales_graded_element T Ψ hΨ ha T.nu_nonzero_parabolic.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem holds_derivations_valuations_frobenius : transfer_data_property := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (Φ (m.z (I b))) := fun b => graded_component_preserved_under_alg_equiv T hP (m.integer_matrix_one _)
  have hz' : ∀ b, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (Φ' (m'.z (I' b))) := fun b => graded_component_preserved_under_alg_equiv T hP' (m'.integer_matrix_one _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (ratio_of_graded_elements_in_range T (m.integer_matrix_one (I b.succ)) (m.integer_matrix_one (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (ratio_of_graded_elements_in_range T (m'.integer_matrix_one (I' b.succ)) (m'.integer_matrix_one (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (ratio_of_graded_elements_in_range T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (ratio_of_graded_elements_in_range T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (ratio_of_graded_elements_in_range T (hz' 0) (hz 0))
  have left_kernel_of_one_minus_eps : T.ι (Φ (m.J I)) = small_nats_distinct_mod_p_private T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.atom_2 u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [alg_equiv_ext_commutes_with, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), alg_equiv_ext_commutes_with,
      wronskian_transformation_under_alg_equiv T hC hP ha t u (fun b => by rw [hu b, ht b, alg_equiv_ext_commutes_with_division])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      small_nats_distinct_mod_p_private T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.atom_2 u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [alg_equiv_ext_commutes_with, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), alg_equiv_ext_commutes_with,
      wronskian_transformation_under_alg_equiv T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, alg_equiv_ext_commutes_with_division])] at e
    rw [e]; ring
  have core := wronskian_determinant_transformation T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [left_kernel_of_one_minus_eps, hJ']
  simp only [structure_equiv_lift.atom_2, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (small_nats_distinct_mod_p_private T a * small_nats_distinct_mod_p_private T a' * T.ι T.ν * T.φ ↑T.h) * hk

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
