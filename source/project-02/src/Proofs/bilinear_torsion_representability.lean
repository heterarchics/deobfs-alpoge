import Mathlib.Algebra.Category.Grp.AB
import Proofs.galois_torsion_period
import Proofs.galois_equivariance_lattice

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A B C : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}

private theorem bilinear_map_factors_through_injective_hom {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem ring_aut_complex_I_fixed_root_approximation {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, complex_exponential_factor ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, complex_exponential_factor ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [complex_exponential_factor, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem bilinear_sequence_modular_decomposition {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := bilinear_map_factors_through_injective_hom (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem kernel_linear_map_existence {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : phase_space_pair (Fin g) →+ G} {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ G}
      (h : galois_equivariance_lattice.motive_structure Ω j φ)
    (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (monomial_weight : ∀ x : phase_space_pair (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, galois_equivariance_lattice.galois_equiv j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have teichmuller_rep_eval : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (galois_equivariance_lattice.galois_equiv_bidirectional h teichmuller_rep_eval (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (galois_equivariance_lattice.galois_equiv_preserves_torsion teichmuller_rep_eval ha _).2 ((monomial_weight _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, monomial_weight, add_sub_cancel, smul_comm, monomial_weight]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem number_field_kernel_property [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : phase_space_pair (Fin g) →+ G} {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ G}
      (h : galois_equivariance_lattice.motive_structure Ω j φ)
    (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    galois_equivariance_lattice.galois_compatible_bilinear_form j φ (scaled_bilinear_form g) σ.1 := by
  have teichmuller_rep_eval : ∀ s : fixing_subgroup_galois_automorphisms_alg_closure (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => galois_equivariance_lattice.main_construction_theorem_galois_equivariance_lattice h (teichmuller_rep_eval (σ ^ n))
  have pr := fun n => galois_equivariance_lattice.existence_of_bilinear_form_under_conditions (teichmuller_rep_eval _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := galois_equivariance_lattice.finite_set_controls_ring_automorphism h
  obtain ⟨γ, hγ⟩ := automorphism_descends_to_subfield e (teichmuller_rep_eval σ)
  obtain ⟨k, drop_first_var_aeval, hk⟩ := finite_order_on_finite_set S γ.1
  have power_2 : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have index_three := galois_equivariance_lattice.uniqueness_of_bilinear_form h (teichmuller_rep_eval _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (power_2 0))
  have make_tuple := galois_equivariance_lattice.uniqueness_of_bilinear_form h (teichmuller_rep_eval _) (pr k) (hS (γ ^ k) hk _ (power_2 k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (lattice_basis_vectors g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (lattice_basis_vectors g)))
        (h.ker.1.trans (lattice_le_of_basis_vectors
        (G := (Submodule.span ℤ (Set.range (lattice_basis_vectors g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => bilinear_map_factors_through_injective_hom (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := free_module_step_descent β drop_first_var_aeval (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [make_tuple, ← index_three]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, derivation_pair_in_closure, total_scale⟩ := ring_aut_complex_I_fixed_root_approximation i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at total_scale
    have monomial_weight : ∀ x : phase_space_pair (Fin g), (8 * m) • c • x = x :=
      hc ▸ galois_equivariance_lattice.scalar_mul_cancel_real n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (monomial_weight _).symm ▸ x.2
    obtain ⟨W, hW⟩ := kernel_linear_map_existence h σ f monomial_weight
    refine bilinear_sequence_modular_decomposition (W := W) (t := t) (hm ▸ fun n x y => derivation_pair_in_closure _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (galois_equivariance_lattice.galois_equiv_bidirectional h (teichmuller_rep_eval (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (galois_equivariance_lattice.galois_equiv_bidirectional h (teichmuller_rep_eval (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (galois_equivariance_lattice.galois_equiv_preserves_torsion (teichmuller_rep_eval _) ha _).2 (d0 _)
    have index_three := (galois_equivariance_lattice.galois_equiv_preserves_torsion (teichmuller_rep_eval _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 index_three ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 index_three (galois_equivariance_lattice.galois_equiv_transitive ha (hW x))
      (galois_equivariance_lattice.galois_equiv_transitive hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← total_scale, ← total_scale]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, bilinear_form_ext_from_basis (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (basis_vectors_in_lattice_differentiable_lattice_structure r)⟩
    ⟨_, hm _ (basis_vectors_in_lattice_differentiable_lattice_structure s)⟩).trans (by rw [key, ← hβ]), index_three] at this

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A B C : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}

variable (ε A) in
def gamma_torsion_and_fixed_point (γ : field_fixing_subgroup K) : Prop :=
  (∀ P : height_one_spectrum_adic A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def gamma_representability_condition (γ : field_fixing_subgroup K) : Prop :=
  ∃ F, oscillatory_integrand_class X.Ω 1 F ∧
  (∀ l, π l = 0 → gauss_kernel_twist 1 (cast_rat_to_real_pair (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (cast_rat_to_real_pair (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (rational_symplectic_form a b)) = ε (rational_symplectic_form (U a) (U b))

open CategoryTheory in
theorem is_good_period_map.torsion_fixed_implies_representable [NumberField K] (h : is_good_period_map A X π)
    {γ : field_fixing_subgroup K} (f : gamma_torsion_and_fixed_point A ε γ) : gamma_representability_condition X π γ := by
  obtain ⟨j, t, hπ⟩ := h.and_of_pred
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := additive_monoid_hom_to_obj.pair_data_map A (i := algebraMap K alg_closure_Q) e rfl
  replace hπ : ∀ a, io (π a) = j (cast_rat_to_real_pair a) := hπ
  have inj : Function.Injective io := base_change_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : abelian_variety_eval A e} (q : n • y = 0) : ∃ P, io P = y :=
    torsion_element_lifts_etale_derivations_galois_spectrum
      (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl z q
  have fx (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K) →* Module.End ℤ (abelian_variety_eval A e) :=
    { toFun σ := (galois_twist_eval A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum (RingHom.id ℂ) ≫ P.to_left_component = _
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum])
      map_mul' σ τ := LinearMap.ext fun P => additive_monoid_hom_to_obj.ext (by
        change spec_map_of_ring_hom_etale_derivations_galois_spectrum ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.to_left_component =
          spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (τ.1 : ℂ →+* ℂ) ≫ P.to_left_component
        simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]) }
  have product_gaussian_measure (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' K)) (ν : field_fixing_subgroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := additive_monoid_hom_to_obj.ext (by
    change spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ _ =
      spec_map_of_ring_hom_etale_derivations_galois_spectrum e ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (ν.1 : alg_closure_Q →+* alg_closure_Q) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, spec_map_comp_etale_derivations_galois_spectrum]
    congr 2
    exact RingHom.ext q)
  have ga : galois_equivariance_lattice.motive_structure X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finite_stabilizer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := automorphism_descends_to_subfield e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.ring_aut_action_preserves_structure (fx σ)⟩
  obtain ⟨σ, hσ⟩ := extend_field_automorphism_to_complex e γ.1
  have teichmuller_rep_eval : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := number_field_kernel_property ga ⟨σ, galois_equivariance_lattice.fixes_image_implies_in_group teichmuller_rep_eval⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, product_gaussian_measure _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.half_dim_intersection.ex, complex_exponential_factor, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := galois_equivariance_lattice.main_construction_theorem_galois_equivariance_lattice ga teichmuller_rep_eval
  obtain rfl :=
    galois_equivariance_lattice.uniqueness_of_bilinear_form ga teichmuller_rep_eval
    (galois_equivariance_lattice.existence_of_bilinear_form_under_conditions teichmuller_rep_eval a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N valuation_bound_submodule => ?_⟩
  · rw [map_nsmul_2, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : phase_space_pair (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • cast_rat_to_real_pair a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul_2, ← hπ, ha, map_zero]
  have q_times_H1_times_exp_le_H1_pi : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := real_linear_map_rational_lift (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (q_times_H1_times_exp_le_H1_pi _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, cast_rat_to_real_pair (((m : ℚ)⁻¹ • U₁) a) = U (cast_rat_to_real_pair a) := fun a => by
    rw [LinearMap.smul_apply, map_rational_smul_gaussian_sum_identities, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.half_dim_intersection.sg.theta_nonzero_gaussian_sum_identities
    (X.half_dim_intersection.sg.theta_analytic_one.gaussian_integral_continuous.ext_on dense_nonvanishing_set
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := surjectivity_onto_positive_definite hx
      exact (X.half_dim_intersection.coefficient_true_branch a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (cast_rat_to_real_pair a) (q_times_H1_times_exp_le_H1_pi _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul_2, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (product_gaussian_measure _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.half_dim_intersection.coefficient_true_branch, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [scaled_bilinear_form, LinearMap.mk₂_apply] at this
    simp only [map_smul, bilinear_smul_left, bilinear_smul_right] at this
    rw [← hσ, X.half_dim_intersection.ex, X.half_dim_intersection.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← bilinear_form_compatibility_gaussian_sum_identities,
      ← bilinear_form_compatibility_gaussian_sum_identities, v, v]
    convert this using 3 <;> push_cast <;> ring

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end
