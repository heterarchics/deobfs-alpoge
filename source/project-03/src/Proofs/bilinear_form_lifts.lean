import Proofs.galois_stabilizer_arithmetic
import Proofs.galois_orbit_integer_forms
import Proofs.lattice_symplectic_form
import Proofs.geometric_sum_divisibility

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A}

theorem bilinear_form_integer_lift {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R} (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem ring_aut_complex_root_property {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ} (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, ex ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) = ζ ^ z := by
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
  have r : ∀ z : ℤ, ex ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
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

theorem bilinear_sequence_modular_bound {L : Type} [AddCommGroup L] {β : ℕ → L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L} {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := bilinear_form_integer_lift (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

open J.galois_orbit_integer_forms in
theorem module_endomorphism_kernel_property {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : V (Fin g) →+ G} {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ G} (h : J.galois_module_structure_galois_lattice_decomposition Ω j φ)
    (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (monomial_weight : ∀ x : V (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, decision_tree_structure j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have teichmuller_rep_eval : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (orbit_surjectivity_galois_orbit_integer_forms h teichmuller_rep_eval (c • x.1)).2
    have := f (m • a) (by rw [← mul_smul]; exact (torsion_equiv_under_sigma teichmuller_rep_eval ha _).2 ((monomial_weight _).symm ▸ x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, monomial_weight, add_sub_cancel, smul_comm, monomial_weight]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

open J.galois_orbit_integer_forms in
theorem number_field_kernel_relation [NumberField K] {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : V (Fin g) →+ G} {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ G} (h : J.galois_module_structure_galois_lattice_decomposition Ω j φ)
    (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    J.galois_orbit_integer_forms.well_typed_assignment j φ (polarization_lattice_span.scaled_symmetric_bilinear_form g) σ.1 := by
  have teichmuller_rep_eval : ∀ s : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K), ∀ z ∈ K, s.1 (e z) = e z := fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => conj h (teichmuller_rep_eval (σ ^ n))
  have pr := fun n => integer_form_implies_compatible (teichmuller_rep_eval _) (a1 n) fun m m0 => let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := canonical_form_compatible h
  obtain ⟨γ, hγ⟩ := ring_aut_extends_to_group_action e (teichmuller_rep_eval σ)
  obtain ⟨k, drop_first_var_aeval, hk⟩ := ideal_theory_valuation.ring_aut_finite_order_on_finite_set S γ.1
  have power_2 : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have index_three := compatible_form_unique h (teichmuller_rep_eval _) (pr 0) (hS (γ ^ 0) (fun _ _ => rfl) _ (power_2 0))
  have make_tuple := compatible_form_unique h (teichmuller_rep_eval _) (pr k) (hS (γ ^ k) hk _ (power_2 k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (polarization_lattice_span.prod_basis_fun_def g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (polarization_lattice_span.prod_basis_fun_def g))) (h.ker.1.trans (polarization_lattice_span.span_le_subgroup
        (G := (Submodule.span ℤ (Set.range (polarization_lattice_span.prod_basis_fun_def g))).toAddSubgroup) fun i => Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => bilinear_form_integer_lift (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := geometric_sum_divisibility.greedy_fix β drop_first_var_aeval (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [make_tuple, ← index_three]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, derivation_pair_in_closure, total_scale⟩ := ring_aut_complex_root_property i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at total_scale
    have monomial_weight : ∀ x : V (Fin g), (8 * m) • c • x = x := hc ▸ J.nat_smul_inv_nat_smul_id_galois_lattice_decomposition n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (monomial_weight _).symm ▸ x.2
    obtain ⟨W, hW⟩ := module_endomorphism_kernel_property h σ f monomial_weight
    refine bilinear_sequence_modular_bound (W := W) (t := t) (hm ▸ fun n x y => derivation_pair_in_closure _ _ ?_)
    obtain ⟨a, ha⟩ := (orbit_surjectivity_galois_orbit_integer_forms h (teichmuller_rep_eval (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ := (orbit_surjectivity_galois_orbit_integer_forms h (teichmuller_rep_eval (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (torsion_equiv_under_sigma (teichmuller_rep_eval _) ha _).2 (d0 _)
    have index_three := (torsion_equiv_under_sigma (teichmuller_rep_eval _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 index_three ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 := e2 _ _ _ _ _ n0 a0 index_three (relation_composition_galois_orbit_integer_forms ha (hW x)) (relation_composition_galois_orbit_integer_forms hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← total_scale, ← total_scale]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, polarization_lattice_span.bilinear_form_uniqueness (A := B 1) (A' := B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (polarization_lattice_span.generator_in_span_polarization_lattice_span r)⟩
    ⟨_, hm _ (polarization_lattice_span.generator_in_span_polarization_lattice_span s)⟩).trans (by rw [key, ← hβ]), index_three] at this

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
