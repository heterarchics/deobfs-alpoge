import Proofs.theta_function_automorphic

open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediate_field_Q_galois_automorphisms_alg_closure}
  {e : alg_closure_Q →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (phase_space_pair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))}
section
variable {j : phase_space_pair (Fin g) →+ A} {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M) →* Module.End ℤ A}
    {τ : RingAut ℂ}
  {a a' a'' b b' : phase_space_pair (Fin g)} {n : ℕ}

variable (j φ) in
def galois_equiv (σ : RingAut ℂ) (a a' : phase_space_pair (Fin g)) : Prop :=
  ∃ h : σ ∈ fixing_subgroup_galois_automorphisms_alg_closure (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem fixes_image_implies_in_group (hσ : ∀ z ∈ M, σ (e z) = e z) :
    σ ∈ fixing_subgroup_galois_automorphisms_alg_closure (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem phi_inverse_cancellation_galois_equivariance_lattice (s : fixing_subgroup_galois_automorphisms_alg_closure (e '' M)) (y : A) :
    φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem phi_injective_galois_equivariance_lattice (s : fixing_subgroup_galois_automorphisms_alg_closure (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem galois_equiv_bidirectional (h : motive_structure Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (a : phase_space_pair (Fin g)) :
    (∃ a', galois_equiv j φ σ a a') ∧ ∃ a', galois_equiv j φ σ a' a :=
  ⟨(h.mem ⟨σ, fixes_image_implies_in_group hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, fixes_image_implies_in_group hσ⟩ : fixing_subgroup_galois_automorphisms_alg_closure _)⁻¹ a).imp fun _ k =>
      ⟨fixes_image_implies_in_group hσ, (congrArg _ k).trans (phi_inverse_cancellation_galois_equivariance_lattice _ _)⟩⟩

theorem galois_equiv_preserves_torsion (_ : ∀ z ∈ M, σ (e z) = e z) (k : galois_equiv j φ σ a a')
    (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (phi_injective_galois_equivariance_lattice _)]

theorem galois_equiv_transitive (h : galois_equiv j φ σ a a') (k : galois_equiv j φ τ a' a'') :
    galois_equiv j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem galois_equiv_reflexive (a : phase_space_pair (Fin g)) : galois_equiv j φ 1 a a :=
  ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem galois_equiv_unique_mod_ker (h : galois_equiv j φ σ a a') (k : galois_equiv j φ σ a a'') :
    a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem finite_galois_determination (h : motive_structure Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) :
    ∃ S : Finset alg_closure_Q,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', galois_equiv j φ σ a a' → galois_equiv j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨fixes_image_implies_in_group hτ, ?_⟩⟩
  have := hS ((⟨σ, fixes_image_implies_in_group hσ⟩ : fixing_subgroup_galois_automorphisms_alg_closure _)⁻¹ * ⟨τ,
    fixes_image_implies_in_group hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← phi_inverse_cancellation_galois_equivariance_lattice ⟨σ, fixes_image_implies_in_group hσ⟩ (φ _ (j a)),
    ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

theorem main_construction_theorem_galois_equivariance_lattice (h : motive_structure Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (phase_space_pair (Fin g))) (F : phase_space_pair (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * symplectic_form_gaussian_sum_identities a b) → oscillatory_integrand_class Ω 1 F ∧ ∀ l ∈ j.ker,
        gauss_kernel_twist 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) (d : ℂ), ∀ a,
        j (n • a) = 0 →
        galois_equiv j φ σ a (U a) ∧ σ (gauss_sum_shifted Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : full_lattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := mem_lattice_implies_exists (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (cast_integer_to_real_pair l) = 0 ↔ ‖P.symm (P (cast_integer_to_real_pair l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (lattice_basis_vectors g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (lattice_basis_vectors g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g)) :=
    ((φ ⟨σ, fixes_image_implies_in_group hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have extended_model {z a} : (z, a) ∈ G ↔ φ ⟨σ, fixes_image_implies_in_group hσ⟩ (j a) = j (P.symm z) :=
    Iff.rfl
  have cg : abelian_variety_data_structure Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (galois_equiv_bidirectional h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (galois_equiv_bidirectional h hσ a).1.elim fun a' k => ⟨P a', extended_model.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [extended_model, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [extended_model, map_zero, map_zero, map_eq_zero_iff _ (phi_injective_galois_equivariance_lattice _)]; rfl,
    fun x => (h.gaussians_is_gaussian ⟨σ, fixes_image_implies_in_group hσ⟩ x).imp fun q k => k.mono fun z k =>
      ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, fin_measurable, q_bracket_bound, pm_identity, ev_negation_identity⟩ := cg.theta_function_automorphic_construction
  let η : phase_space_pair (Fin g) → ℂ :=
    fun a => Complex.exp (-(Real.pi / 2) * hermitian_form H (P a) (P a))
  have specialized_dimension := differentiable_pi.1 fin_measurable.diff
  let A : LinearMap.BilinForm ℝ (phase_space_pair (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (hermitian_form H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitian_form, mulVec_add]) (fun _ _ _ => by
      simp [hermitian_form, mulVec_smul])
    (fun _ _ _ => by simp [hermitian_form]) fun _ _ _ => by simp [hermitian_form]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = complex_exponential_factor (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, q_bracket_bound (P l) ⟨l, hl, rfl⟩, smul_smul, complex_exponential_factor]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, bilinear_form_additivity_differentiable_lattice_structure,
        hermitian_form_conjugate_symmetry_differentiable_lattice_structure_3 fin_measurable.is_K (P a) (P l)]
      congr 1
      have := Complex.sub_conj (hermitian_form H (P a) (P l))
      push_cast at this
      change _ = _ * ((hermitian_form H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := pm_identity 0 0 G.zero_mem
    exact (two_four h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (theta_automorphy_condition.theta_automorphy_consequences fin_measurable lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ :=
      hermitian_form_differentiable_extension h.sg fin_measurable.is_K fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((specialized_dimension 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • shifted_momentum Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, complex_exponential_factor, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [hermitian_form, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [gauss_kernel_twist, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← is_additive_to_multiplicative, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      bilinear_smul_left, bilinear_smul_left, bilinear_smul_right,
        bilinear_antisymmetric l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, complex_exp_zero, one_mul]
  · obtain ⟨U, d, hU⟩ := ev_negation_identity n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨fixes_image_implies_in_group hσ, u1⟩, ?_, fun b hb => (witt_vector_generator_root_height_bounds_3_2 b hb).trans (by
      rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : phase_space_pair (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun primrec_snd_unpair 0).trans (mul_assoc _ _ _))
    have : scale_lattice_point (0 : pair_of_fin_functions (Fin g) 4) = 0 := by ext <;> simp [scale_lattice_point]
    rw [gauss_sum_eval_scaled, this, translation_by_zero_is_identity, Nat.cast_smul_eq_nsmul]

variable (j) in
def integer_valued_on_kernel (B : LinearMap.BilinForm ℝ (phase_space_pair (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def galois_compatible_bilinear_form (B : LinearMap.BilinForm ℝ (phase_space_pair (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → galois_equiv j φ σ a a' →
    galois_equiv j φ σ b b' →
    σ (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b) ^ (2 * n)) = complex_exponential_factor (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (phase_space_pair (Fin g))}

theorem existence_of_bilinear_form_under_conditions (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : integer_valued_on_kernel j B)
    (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g), ∀ a, j (n • a) = 0 →
      galois_equiv j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (B (U a) (U b))) :
        galois_compatible_bilinear_form j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ :=
    hB _ (galois_equiv_unique_mod_ker m (hU a ha).1) _
    ((galois_equiv_preserves_torsion hσ m' n).1 hb)
  obtain ⟨y, hy⟩ :=
    hB _ ((galois_equiv_preserves_torsion hσ (hU a ha).1 n).1 ha) _ (galois_equiv_unique_mod_ker m'
    (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← scalar_pow_mul, ← scalar_pow_mul]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (periodic_mod_two (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem uniqueness_of_bilinear_form (h : motive_structure Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (k : galois_compatible_bilinear_form j φ B σ)
    (k' : galois_compatible_bilinear_form j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine bilinear_form_ext_from_basis m0 fun i i' => ?_
  have h1 := hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i)
  have h2 := hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i')
  generalize m • lattice_basis_vectors g i = x at h1
  generalize m • lattice_basis_vectors g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : phase_space_pair (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (galois_equiv_bidirectional h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (galois_equiv_bidirectional h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (galois_equiv_preserves_torsion hσ ha n).2 (by rwa [c])
  have exponential_size_bound := (galois_equiv_preserves_torsion hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 exponential_size_bound ha hb).symm.trans (k' n a b _ _ n0 a1 exponential_size_bound ha hb)
  rw [← scalar_pow_mul, ← scalar_pow_mul] at q
  obtain ⟨z, hz⟩ :=
    unit_character_implies_integer (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (complex_exp_never_zero ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← is_additive_to_multiplicative, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem power_of_pair_lies_in_image_of_e (h : motive_structure Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0)
    (hb : j (n • b) = 0) :
    ∃ z, e z = complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_l.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := mem_lattice_iff_exists_l.1 (h.ker.1 hb)
  have := bilinear_on_lattice_components l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left,
    bilinear_smul_right] at this
  refine adjoin_membership_in_base_field e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n
    (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← scalar_pow_mul, periodic_mod_two (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), complex_exp_zero]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem countability_of_bilinear_forms (h : motive_structure Ω j φ) :
    {B | integer_valued_on_kernel j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (phase_space_pair (Fin g))) (i : (Fin g ⊕ Fin g) ×
      (Fin g ⊕ Fin g)) =>
      B (m • lattice_basis_vectors g i.1) (m • lattice_basis_vectors g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => bilinear_form_ext_from_basis m0 fun i i' =>
        congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ :=
    k _ (hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i.1)) _
    (hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i.2))
  exact ⟨z, hz.symm⟩

theorem finite_set_controls_ring_automorphism (h : motive_structure Ω j φ) :
    ∃ S : Finset alg_closure_Q, ∀ γ : field_fixing_subgroup M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → galois_compatible_bilinear_form j φ (scaled_bilinear_form g) σ := by
  have teichmuller_rep_eval : ∀ {γ : field_fixing_subgroup M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M,
    σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (countability_of_bilinear_forms h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset alg_closure_Q,
      ∀ (γ γ' : field_fixing_subgroup M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', galois_equiv j φ σ a a' → galois_equiv j φ σ' a a') ∧ (∀ b', galois_equiv j φ σ b b' →
        galois_equiv j φ σ' b b') ∧
        σ (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b) ^ (2 * n)) = σ'
          (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := finite_galois_determination h n0 ha
    obtain ⟨S', hS'⟩ := finite_galois_determination h n0 hb
    obtain ⟨z, hz⟩ := power_of_pair_lies_in_image_of_e h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (teichmuller_rep_eval h₃) (teichmuller_rep_eval h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (teichmuller_rep_eval h₃) (teichmuller_rep_eval h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ :=
    pigeonhole_galois_finite_set (M := M) (ι := {B | integer_valued_on_kernel j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → galois_compatible_bilinear_form j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := extend_ring_aut_to_complex e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := main_construction_theorem_galois_equivariance_lattice h (teichmuller_rep_eval h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, sum_problem_instance_parameters, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (existence_of_bilinear_form_under_conditions (teichmuller_rep_eval h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (sum_problem_instance_parameters _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, galois_compatible_bilinear_form, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := extend_ring_aut_to_complex e γ'.1
      obtain ⟨u₁, sum_problem_instance_parameters, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (sum_problem_instance_parameters _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := extend_ring_aut_to_complex e γ₀.1
  obtain ⟨a'', q⟩ := (galois_equiv_bidirectional h (teichmuller_rep_eval h₀) a').1
  obtain ⟨b'', q'⟩ := (galois_equiv_bidirectional h (teichmuller_rep_eval h₀) b').1
  have e1 := k γ₀ (by
    simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0
      ((galois_equiv_preserves_torsion (teichmuller_rep_eval hσ) m n).1 ha)
    ((galois_equiv_preserves_torsion (teichmuller_rep_eval hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb
      (galois_equiv_transitive m q) (galois_equiv_transitive m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [scaled_bilinear_form]

end

theorem motive_structure.linear_map_and_scalar_existence_for_automorphism [NumberField M] {j : phase_space_pair (Fin g) →+ A}
    {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M) →* Module.End ℤ A}
    (h : motive_structure Ω j φ) :
    ∃ S : Finset alg_closure_Q, ∀ σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) (d : ℂ), (∀ l ∈ lattice_subgroup_generated_by_integer_cast g,
        U l ∈ lattice_subgroup_generated_by_integer_cast g) ∧ ∀ a, n • a ∈ lattice_subgroup_generated_by_integer_cast g →
        φ σ (j a) = j (U a) ∧ σ.1 (gauss_sum_shifted Ω a) = d * gauss_sum_shifted Ω (U a) ∧
          ∀ b, n • b ∈ lattice_subgroup_generated_by_integer_cast g →
            σ.1 (complex_exponential_factor (symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (symplectic_form_gaussian_sum_identities (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := finite_set_controls_ring_automorphism h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : phase_space_pair (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x :=
    fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => finite_galois_determination h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • lattice_basis_vectors g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (basis_vectors_in_lattice_differentiable_lattice_structure i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := automorphism_descends_to_subfield e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have teichmuller_rep_eval : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := main_construction_theorem_galois_equivariance_lattice h teichmuller_rep_eval
  obtain rfl :=
    uniqueness_of_bilinear_form h teichmuller_rep_eval (existence_of_bilinear_form_under_conditions teichmuller_rep_eval a1 fun n n0 =>
    let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (phase_space_pair (Fin g)) :=
    (lattice_subgroup_generated_by_integer_cast g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : phase_space_pair (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have q_times_H1_times_exp_le_H1_pi : ∀ a ∈ Λ, galois_equiv j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have H1_pi_plus_terms_le_exp_T : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ lattice_subgroup_generated_by_integer_cast g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ lattice_subgroup_generated_by_integer_cast g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (lattice_basis_vectors g i) - lattice_basis_vectors g i) ∈ lattice_subgroup_generated_by_integer_cast g :=
    fun i => by
    have := h.ker.1 (galois_equiv_unique_mod_ker
      (q_times_H1_times_exp_le_H1_pi _ (H1_pi_plus_terms_le_exp_T _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ basis_vectors_in_lattice_differentiable_lattice_structure i)))
      (hS i 1 σ (fun _ _ => rfl) teichmuller_rep_eval (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (galois_equiv_reflexive _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l',
    U (cast_integer_to_real_pair l) = cast_integer_to_real_pair l + ((2 * c : ℕ) : ℝ) • cast_integer_to_real_pair l' := fun l => by
    obtain ⟨l', e⟩ :=
      mem_lattice_iff_exists_l.1 (lattice_le_of_basis_vectors (G := (lattice_subgroup_generated_by_integer_cast g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (mem_lattice_iff_exists_l.2 ⟨l,
        rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have weight_vector_root_height_bounds_3_3 : ∀ a ∈ Λ, ∀ b ∈ Λ,
    σ (complex_exponential_factor (symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (symplectic_form_gaussian_sum_identities (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [scaled_bilinear_form, LinearMap.mk₂_apply] at this
    simp only [map_smul, bilinear_smul_left, bilinear_smul_right] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ :=
    theta_function_transformation_law_gaussian_sum_identities (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by
      ring⟩) h.sg.theta_analytic_one f1
    h.sg.theta_nonzero_gaussian_sum_identities (fun l => by
      rw [← Int.cast_natCast, ← lattice_map_smul_gaussian_sum_identities, h.sg.theta_shift_sign,
        Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (mem_lattice_iff_exists_l.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) weight_vector_root_height_bounds_3_3
    (fun l => H1_pi_plus_terms_le_exp_T _ (one_dvd _) (by simpa using mem_lattice_iff_exists_l.2 ⟨l, rfl⟩))
    fun b => H1_pi_plus_terms_le_exp_T (k := c) _ ⟨n * 2, by ring⟩ ((canonical_rep_times_m_is_embedding b).elim fun l e =>
      mem_lattice_iff_exists_l.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have cp_log_q_times_H1_pi_le_q_times : ∀ a, n • a ∈ lattice_subgroup_generated_by_integer_cast g → a ∈ Λ := fun a => H1_pi_plus_terms_le_exp_T a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(q_times_H1_times_exp_le_H1_pi a (cp_log_q_times_H1_pi_le_q_times a ha)).2, hd a (cp_log_q_times_H1_pi_le_q_times a ha),
    fun b hb => weight_vector_root_height_bounds_3_3 a (cp_log_q_times_H1_pi_le_q_times a ha) b (cp_log_q_times_H1_pi_le_q_times b hb)⟩⟩
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_l.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (mem_lattice_iff_exists_l.2 ⟨l', rfl⟩) _)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice
