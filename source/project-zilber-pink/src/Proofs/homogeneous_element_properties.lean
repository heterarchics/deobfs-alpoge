import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace

open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C parabolic_automorphism_structure)

section section_name_14
variable {T : structure_equiv_lift}

theorem homogeneous_iff_eigenvalue {j : ℕ} {f : T.R} : T.cyclic_vector_property_cartan_subalgebra_spectral j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem zero_is_homogeneous_frame_derivation_lift_2 (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j 0 := homogeneous_iff_eigenvalue.2 fun s x => by simp

theorem one_is_homogeneous_zero_frame_derivation_lift_2 : T.cyclic_vector_property_cartan_subalgebra_spectral 0 1 := homogeneous_iff_eigenvalue.2 fun s x => by simp

theorem algebra_map_is_homogeneous_zero_frame_derivation_lift_2 (q : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R q) := homogeneous_iff_eigenvalue.2 fun s x => by simp

theorem homogeneous_mul_frame_derivation_lift_2 {i j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral i f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral (i + j) (f * g) :=
  homogeneous_iff_eigenvalue.2 fun s x => by rw [map_mul, map_mul, homogeneous_iff_eigenvalue.1 hf s x, homogeneous_iff_eigenvalue.1 hg s x, pow_add]; ring

theorem homogeneous_add_frame_derivation_lift_2 {j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral j (f + g) :=
  homogeneous_iff_eigenvalue.2 fun s x => by rw [map_add, map_add, homogeneous_iff_eigenvalue.1 hf s x, homogeneous_iff_eigenvalue.1 hg s x]; ring

theorem homogeneous_neg_frame_derivation_lift_2 {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (-f) :=
  homogeneous_iff_eigenvalue.2 fun s x => by rw [map_neg, map_neg, homogeneous_iff_eigenvalue.1 hf s x]; ring

theorem homogeneous_pow {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (one_is_homogeneous_zero_frame_derivation_lift_2 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact homogeneous_mul_frame_derivation_lift_2 ih hf

theorem ev_zero_implies_zero {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn algebraic_closure_Q_in_C id ({f} : Set T.R) := (linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem polynomial_identity_coefficients (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem homogeneous_decomposition_unique {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply polynomial_identity_coefficients N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := homogeneous_iff_eigenvalue.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [homogeneous_iff_eigenvalue.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => ev_zero_implies_zero fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply ev_zero_implies_zero; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply ev_zero_implies_zero; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem divisibility_cancellation {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) (h_sum_le_tower : T.cyclic_vector_property_cartan_subalgebra_spectral (l + j) (a * g)) : T.cyclic_vector_property_cartan_subalgebra_spectral l a := by
  obtain ⟨N, c, hc, ha⟩ := T.to_onnf_abbrev a
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi zero_set_degree_bound_degree_bounds_and_linear_dependence
    have hm : c i * g = 0 := by
      apply ev_zero_implies_zero; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (polynomial_identity_coefficients N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg zero_set_degree_bound_degree_bounds_and_linear_dependence, zero_mul]
        · intro s hs
          have e1 := homogeneous_iff_eigenvalue.1 h_sum_le_tower (Units.mk0 s hs) x
          have e2 := homogeneous_iff_eigenvalue.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have g_inverse_lipschitz : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [homogeneous_iff_eigenvalue.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := g_inverse_lipschitz
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi zero_set_degree_bound_degree_bounds_and_linear_dependence => house_zero_eq_zero_house_function_and_theta_polynomials i hi zero_set_degree_bound_degree_bounds_and_linear_dependence)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => house_zero_eq_zero_house_function_and_theta_polynomials i hi (fun h => hl (h ▸ hi)))]
    exact zero_is_homogeneous_frame_derivation_lift_2 l

theorem subgroup_mem_mul_closed {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.span_implies A) (hg : g ∈ T.span_implies A) : f * g ∈ T.span_implies A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem subgroup_mem_add_closed {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.span_implies A) (hg : g ∈ T.span_implies A) : f + g ∈ T.span_implies A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem subgroup_mem_neg_closed {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.span_implies A) : -f ∈ T.span_implies A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem subgroup_mem_one {A : Subgroup T.G} : (1 : T.R) ∈ T.span_implies A := fun γ _ => map_one _
theorem subgroup_mem_zero {A : Subgroup T.G} : (0 : T.R) ∈ T.span_implies A := fun γ _ => map_zero _
theorem subgroup_mem_pow_closed {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.span_implies A) (n : ℕ) : f ^ n ∈ T.span_implies A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_bot_subgroup_universal (f : T.R) : f ∈ T.span_implies ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem val_unique_frame_derivation_lift {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add_frame_derivation_lift {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_at_7, h_c_bound_2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, subgroup_mem_add_closed (subgroup_mem_mul_closed hf hg') (subgroup_mem_mul_closed hf' hg), g * g', subgroup_mem_mul_closed hg hg',
    homogeneous_add_frame_derivation_lift_2 (homogeneous_mul_frame_derivation_lift_2 bilinear_form_action_on_basis h_c_bound_2) (by rw [add_comm]; exact homogeneous_mul_frame_derivation_lift_2 h_diff_at_7 eigenvalue_equation_for_P_e), homogeneous_mul_frame_derivation_lift_2 eigenvalue_equation_for_P_e h_c_bound_2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul_frame_derivation_lift {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_at_7, h_c_bound_2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', subgroup_mem_mul_closed hf hf', g * g', subgroup_mem_mul_closed hg hg', homogeneous_mul_frame_derivation_lift_2 bilinear_form_action_on_basis h_diff_at_7, homogeneous_mul_frame_derivation_lift_2 eigenvalue_equation_for_P_e h_c_bound_2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem val_neg_frame_derivation_lift {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  refine ⟨j, -f, subgroup_mem_neg_closed hf, g, hg, homogeneous_neg_frame_derivation_lift_2 bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero_frame_derivation_lift_2 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, subgroup_mem_zero, 1, subgroup_mem_one, zero_is_homogeneous_frame_derivation_lift_2 0, one_is_homogeneous_zero_frame_derivation_lift_2, by simp, by simp, by simp⟩

theorem val_one_frame_derivation_lift_2 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, subgroup_mem_one, 1, subgroup_mem_one, one_is_homogeneous_zero_frame_derivation_lift_2, one_is_homogeneous_zero_frame_derivation_lift_2, by simp, by simp, by simp⟩

theorem val_inv_frame_derivation_lift_2 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have rational_in_zmultiples_implies_zero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply rational_in_zmultiples_implies_zero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, eigenvalue_equation_for_P_e, bilinear_form_action_on_basis, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end section_name_14

def valuation_subring_frame_derivation_lift_2 (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul_frame_derivation_lift h h'⟩
  one_mem' := ⟨1, val_one_frame_derivation_lift_2⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add_frame_derivation_lift h h'⟩
  zero_mem' := ⟨0, val_zero_frame_derivation_lift_2⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, val_neg_frame_derivation_lift h⟩

theorem mem_val_iff_exists_val_witness {T : structure_equiv_lift} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ valuation_subring_frame_derivation_lift_2 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def valuation_ring_to_complex_frame_derivation_lift (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : valuation_subring_frame_derivation_lift_2 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := val_unique_frame_derivation_lift (Classical.choose_spec (valuation_subring_frame_derivation_lift_2 T A x).one_mem) val_one_frame_derivation_lift_2
  map_mul' a b := val_unique_frame_derivation_lift (Classical.choose_spec (a * b).2) (val_mul_frame_derivation_lift (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := val_unique_frame_derivation_lift (Classical.choose_spec (valuation_subring_frame_derivation_lift_2 T A x).zero_mem) val_zero_frame_derivation_lift_2
  map_add' a b := val_unique_frame_derivation_lift (Classical.choose_spec (a + b).2) (val_add_frame_derivation_lift (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem valuation_ring_to_complex_satisfies_val {T : structure_equiv_lift} {A : Subgroup T.G} {x : T.X} (a : valuation_subring_frame_derivation_lift_2 T A x) : Val A x a.1 (valuation_ring_to_complex_frame_derivation_lift T A x a) :=
  Classical.choose_spec a.2

theorem exists_subring_with_val_to_complex (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨valuation_subring_frame_derivation_lift_2 T A x, valuation_ring_to_complex_frame_derivation_lift T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, val_unique_frame_derivation_lift (valuation_ring_to_complex_satisfies_val ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact valuation_ring_to_complex_satisfies_val ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv_frame_derivation_lift_2 (valuation_ring_to_complex_satisfies_val a) ha⟩

def lift_through_phi_frame_derivation_lift_2 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem lift_through_phi_applies_phi {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_through_phi_frame_derivation_lift_2 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def lift_ring_hom_frame_derivation_lift_2 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := lift_through_phi_frame_derivation_lift_2 T Ψ h
  map_one' := T.φ.injective (by rw [lift_through_phi_applies_phi, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [lift_through_phi_applies_phi, map_mul, map_mul, lift_through_phi_applies_phi, lift_through_phi_applies_phi])
  map_zero' := T.φ.injective (by rw [lift_through_phi_applies_phi, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [lift_through_phi_applies_phi, map_add, map_add, lift_through_phi_applies_phi, lift_through_phi_applies_phi])

theorem lift_ring_hom_applies_phi {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_ring_hom_frame_derivation_lift_2 T Ψ h s) = Ψ s := lift_through_phi_applies_phi T Ψ h s

section section_proof
variable {T : structure_equiv_lift}

def galois_action_on_omega (T : structure_equiv_lift) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem galois_action_on_omega_maps_embedding (g : T.G) (r : T.R) : galois_action_on_omega T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_g_inverse_rho_g_inv (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem galois_action_on_omega_inverse (g : T.G) (y : T.Ω) : galois_action_on_omega T g (galois_action_on_omega T g⁻¹ y) = y := by
  have : ((galois_action_on_omega T g).toRingHom.comp (galois_action_on_omega T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [galois_action_on_omega_maps_embedding, galois_action_on_omega_maps_embedding, rho_g_inverse_rho_g_inv]
  exact congrArg (fun ψ => ψ y) this

theorem ev_galois_action (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem valuation_invariant_under_galois_frame_derivation_lift {j : ℕ} {f : T.R} (g : T.G) (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (T.ρ g f) :=
  homogeneous_iff_eigenvalue.2 fun s x => by rw [ev_galois_action, ev_galois_action, T.mapped_G_satisfies_condition, homogeneous_iff_eigenvalue.1 hf]

theorem galois_action_preserves_phi_range (g : T.G) (a : T.F) : galois_action_on_omega T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.range_characterization_of_embedding (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.range_characterization_of_embedding _).2 ⟨j, T.ρ g f, T.ρ g h, valuation_invariant_under_galois_frame_derivation_lift g hf, valuation_invariant_under_galois_frame_derivation_lift g hh, ?_⟩
  rw [ha, map_div₀, galois_action_on_omega_maps_embedding, galois_action_on_omega_maps_embedding]

def galois_action_on_F (T : structure_equiv_lift) (g : T.G) : T.F →+* T.F :=
  lift_ring_hom_frame_derivation_lift_2 T ((galois_action_on_omega T g).toRingHom.comp T.φ) (fun a => galois_action_preserves_phi_range g a)

theorem phi_commutes_with_group_action_lift (g : T.G) (a : T.F) : T.φ (galois_action_on_F T g a) = galois_action_on_omega T g (T.φ a) :=
  lift_ring_hom_applies_phi T _ _ a

theorem existence_of_valuation_preserving_map (T : structure_equiv_lift) : ∀ g : T.G, ∃ π, rho_structure g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨galois_action_on_F T g⁻¹, fun a => phi_commutes_with_group_action_lift g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, bilinear_form_action_on_basis, h_is_unit_diff, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_bot_subgroup_universal _, T.ρ g h, mem_bot_subgroup_universal _, valuation_invariant_under_galois_frame_derivation_lift g bilinear_form_action_on_basis, valuation_invariant_under_galois_frame_derivation_lift g h_is_unit_diff,
      by rwa [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action], ?_, by rw [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action]; exact hc⟩
    rw [phi_commutes_with_group_action_lift] at ha
    have := congrArg (galois_action_on_omega T g) ha
    rwa [map_mul, galois_action_on_omega_inverse, galois_action_on_omega_maps_embedding, galois_action_on_omega_maps_embedding] at this
  · rintro ⟨j, f, -, h, -, bilinear_form_action_on_basis, h_is_unit_diff, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_bot_subgroup_universal _, T.ρ g⁻¹ h, mem_bot_subgroup_universal _, valuation_invariant_under_galois_frame_derivation_lift g⁻¹ bilinear_form_action_on_basis, valuation_invariant_under_galois_frame_derivation_lift g⁻¹ h_is_unit_diff,
      by rwa [ev_galois_action, inv_inv], ?_, by rw [ev_galois_action, ev_galois_action, inv_inv]; exact hc⟩
    rw [phi_commutes_with_group_action_lift, ← galois_action_on_omega_maps_embedding, ← galois_action_on_omega_maps_embedding, ← map_mul, ha]

theorem nonvanishing_evaluation_implies_nonzero_embedding {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem ratio_of_embeddings_in_phi_range (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.range_characterization_of_embedding _).2 ⟨1, m.z l, m.z i0, m.integer_matrix_one l, m.integer_matrix_one i0, rfl⟩

def preimage_under_phi (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (ratio_of_embeddings_in_phi_range m i0 l))

theorem phi_of_preimage_equals_ratio (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.φ (preimage_under_phi m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (ratio_of_embeddings_in_phi_range m i0 l))

theorem sum_of_derivations_applied_to_element {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_expansion_in_basis_frame_derivation_lift_2 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_of_derivations_applied_to_element]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_dual_basis_formula_frame_derivation_lift_2 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_expansion_in_basis_frame_derivation_lift_2 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [derivation_expansion_in_basis_frame_derivation_lift_2 D (t j), derivation_expansion_in_basis_frame_derivation_lift_2 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_expansion_in_basis_frame_derivation_lift_2 D a).symm

theorem existence_of_special_element_frame_derivation_lift (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ c : local_chart_structure_nonvanishing_interpolation m T.n, c.monotone_predicate_le x := by
  obtain ⟨I, hI, -⟩ := m.derivative_injectivity x
  let t : Fin T.n → T.F := fun b => preimage_under_phi m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => phi_of_preimage_equals_ratio m (I 0) (I b.succ))
    rw [structure_equiv_lift.atom_2, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨phi_of_preimage_equals_ratio m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_of_derivations_applied_to_element]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_vanishes_on_ring_hom_image_frame_derivation_lift_2 {K : Type} [Field K] (ψ : algebraic_closure_Q_in_C →+* K) (D : Derivation ℤ K K) (q : algebraic_closure_Q_in_C) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have norm_quotient_ge_one : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, norm_quotient_ge_one, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem rho_fixes_z_elements (m : T.main_structure_graded_algebra_evaluation_complex) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem group_action_fixes_preimage (m : T.main_structure_graded_algebra_evaluation_complex) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : galois_action_on_F T γ (preimage_under_phi m i0 l) = preimage_under_phi m i0 l :=
  T.φ.injective (by rw [phi_commutes_with_group_action_lift, phi_of_preimage_equals_ratio, map_div₀, galois_action_on_omega_maps_embedding, galois_action_on_omega_maps_embedding, rho_fixes_z_elements m hγ, rho_fixes_z_elements m hγ])

theorem group_action_inverse_cancellation_frame_derivation_lift (γ : T.G) (a : T.F) : galois_action_on_F T γ (galois_action_on_F T γ⁻¹ a) = a :=
  T.φ.injective (by rw [phi_commutes_with_group_action_lift, phi_commutes_with_group_action_lift, galois_action_on_omega_inverse])

theorem derivation_preserves_group_invariant (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : galois_action_on_F T γ⁻¹ a = a) : galois_action_on_F T γ (d i a) = d i a := by
  have eval_exact_point_eq : ∀ b, galois_action_on_F T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [phi_commutes_with_group_action_lift, ht, map_div₀, galois_action_on_omega_maps_embedding, galois_action_on_omega_maps_embedding, rho_fixes_z_elements m (inv_mem hγ), rho_fixes_z_elements m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => galois_action_on_F T γ (d i (galois_action_on_F T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show galois_action_on_F T γ (d i (galois_action_on_F T γ⁻¹ (a * b))) = a • galois_action_on_F T γ (d i (galois_action_on_F T γ⁻¹ b)) + b • galois_action_on_F T γ (d i (galois_action_on_F T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, group_action_inverse_cancellation_frame_derivation_lift, group_action_inverse_cancellation_frame_derivation_lift,
        smul_eq_mul, smul_eq_mul])
  have d_prime_eq_one : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show galois_action_on_F T γ (d i (galois_action_on_F T γ⁻¹ (t b))) = _
    rw [eval_exact_point_eq, hdt]
    split_ifs <;> simp
  have h := derivation_dual_basis_formula_frame_derivation_lift_2 rfl t d hdt D' a
  simp only [d_prime_eq_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = galois_action_on_F T γ (d i a) := by show galois_action_on_F T γ (d i (galois_action_on_F T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem ratio_is_in_value_group (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.span_implies m.Γ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (preimage_under_phi m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := preimage_under_phi m (I 0) l with hu
  have left_kernel_of_one_minus_eps : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have exp_nilpotent_intertiner : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_dual_basis_formula_frame_derivation_lift_2 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_exists_t_prime : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact phi_of_preimage_equals_ratio m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, exp_nilpotent_intertiner a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.atom_2 (Function.update t i u) = T.atom_2 t * (T.φ (d i u)) ^ T.k := by
    rw [structure_equiv_lift.atom_2, structure_equiv_lift.atom_2, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) h_exists_t_prime, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨height_zero_real, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h_poly_f_in_t : height_zero_real ∈ T.span_implies m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← galois_action_on_omega_maps_embedding, hr0, map_mul, galois_action_on_omega_maps_embedding, m.congruence_vanishing_with_moment_data I γ hγ, ← phi_commutes_with_group_action_lift,
      derivation_preserves_group_invariant m I t d ht hdt hγ i u (group_action_fixes_preimage m (inv_mem hγ) (I 0) l)]
  have phi_injective_3 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply left_kernel_of_one_minus_eps
    have hj := m.jac I t ht
    rw [structure_equiv_lift.atom_2, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨delta_x_expansion_sum, f1, g1, hf1, hg1, he1⟩ :=
    (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply phi_injective_3; rw [he1, map_zero, div_zero]
  have h_map_ne_zero_2 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_j_le_span : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [structure_equiv_lift.atom_2, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_map_ne_zero_2]
  have h_martingale_integral_3 : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) (m.J I) := by
    apply divisibility_cancellation hg10 hg1
    rw [h_j_le_span, show T.k * (T.n + 1) + 1 + delta_x_expansion_sum = 1 * (T.k * (T.n + 1)) + (1 + delta_x_expansion_sum) by ring]
    exact homogeneous_mul_frame_derivation_lift_2 (homogeneous_pow (m.integer_matrix_one (I 0)) _) (homogeneous_mul_frame_derivation_lift_2 T.nu_nonzero_parabolic.2 hf1)
  have h_martingale_integral_2 : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) height_zero_real := by
    obtain ⟨delta_eq_difference, f2, g2, hf2, hg2, e2_intertwining⟩ := (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases eventually_self : g2 = 0
    · have h0 : height_zero_real = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, e2_intertwining, eventually_self, map_zero, div_zero, mul_zero]
      rw [h0]; exact zero_is_homogeneous_frame_derivation_lift_2 _
    · apply divisibility_cancellation eventually_self hg2
      have h1 : height_zero_real * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, e2_intertwining, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 eventually_self)]
      rw [h1]; exact homogeneous_mul_frame_derivation_lift_2 h_martingale_integral_3 hf2
  exact ⟨height_zero_real, h_poly_f_in_t, h_martingale_integral_2, by rw [hr0, mul_comm]⟩

theorem eval2_homogeneous_scaling_frame_derivation_lift_2 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem ev_aeval_commute_frame_derivation_lift (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (Q : MvPolynomial m.κ algebraic_closure_Q_in_C) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem aeval_homogeneous_is_homogeneous (m : T.main_structure_graded_algebra_evaluation_complex) {Q : MvPolynomial m.κ algebraic_closure_Q_in_C} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.cyclic_vector_property_cartan_subalgebra_spectral i (MvPolynomial.aeval m.z Q) := homogeneous_iff_eigenvalue.2 fun s x => by
  rw [ev_aeval_commute_frame_derivation_lift, ev_aeval_commute_frame_derivation_lift]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [homogeneous_iff_eigenvalue.1 (m.integer_matrix_one l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval2_homogeneous_scaling_frame_derivation_lift_2 _ _ _ hQ]

def phi_ring_hom (T : structure_equiv_lift) : algebraic_closure_Q_in_C →+* T.F :=
  lift_ring_hom_frame_derivation_lift_2 T (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R)) (fun q => (T.range_characterization_of_embedding _).2 ⟨0, algebraMap algebraic_closure_Q_in_C T.R q, 1, algebra_map_is_homogeneous_zero_frame_derivation_lift_2 q, one_is_homogeneous_zero_frame_derivation_lift_2,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem phi_of_construction (q : algebraic_closure_Q_in_C) : T.φ (phi_ring_hom T q) = T.ι (algebraMap algebraic_closure_Q_in_C T.R q) := lift_ring_hom_applies_phi T _ _ q


end section_proof

section h_section_70
variable {T : structure_equiv_lift}

theorem existence_linear_combination (m : T.main_structure_graded_algebra_evaluation_complex) (u : T.X → T.R) (hu : ∀ x, u x ∈ T.span_implies m.Γ ∧ T.ev x (u x) ≠ 0) :
    ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.span_implies m.Γ) ∧
      m.monomial_two_var c ^ k = ∑ j, b j * u (x j) := by
  classical
  have hrep : ∀ x, ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = u x := fun x => by
    have h1 : u x ∈ (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full _).1 (hu x).1
    exact (AlgHom.mem_range _).1 h1
  choose sc_extended_class hPx using hrep
  have h_germ_hom_mem : ∀ c ∈ m.χ, MvPolynomial.monomial c (1 : algebraic_closure_Q_in_C) ∈
      (RingHom.ker (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z) ⊔ Ideal.span (Set.range sc_extended_class)).radical := by
    intro c hc
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => ?_
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    by_contra kernel_nonzero
    have hsupp : ∀ i ∈ c.support, w i ≠ 0 := by
      intro i hi h0; apply kernel_nonzero
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero hi (by rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x', hx'⟩ := (m.special_mu_set w).2 ⟨⟨c, hc, hsupp⟩, fun P hP => hw P (Ideal.mem_sup_left (RingHom.mem_ker.2 hP))⟩
    have h0 := hw (sc_extended_class x') (Ideal.mem_sup_right (Ideal.subset_span ⟨x', rfl⟩))
    apply (hu x').2
    rw [← hPx x', ev_aeval_commute_frame_derivation_lift, ← hx']
    exact h0
  have hc : ∀ c ∈ m.χ, ∃ (k : ℕ) (T' : Finset (MvPolynomial m.κ algebraic_closure_Q_in_C)), (T' : Set _) ⊆ Set.range sc_extended_class ∧
      ∃ p ∈ RingHom.ker (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z), ∃ q ∈ Submodule.span (MvPolynomial m.κ algebraic_closure_Q_in_C) (T' : Set _),
        p + q = (MvPolynomial.monomial c (1 : algebraic_closure_Q_in_C)) ^ k := by
    intro c hc
    obtain ⟨k, hk⟩ := h_germ_hom_mem c hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hk
    obtain ⟨T', hT', h_q_exists_4⟩ := Submodule.mem_span_finite_of_mem_span hq
    exact ⟨k, T', hT', p, hp, q, h_q_exists_4, hpq⟩
  choose! derivation_vanishes_on_k0 tau_condition h_continuous_4 pc hpc qc hqc transition_matrix using hc
  let height_bound_embedding_conditions_and_enumeration : Finset (MvPolynomial m.κ algebraic_closure_Q_in_C) := m.χ.biUnion tau_condition
  have h_open_cover_2 : ∀ t : height_bound_embedding_conditions_and_enumeration, ∃ x, sc_extended_class x = t.1 := by
    intro t
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 t.2
    exact h_continuous_4 c hc htc
  choose block_embed hxt using h_open_cover_2
  refine ⟨height_bound_embedding_conditions_and_enumeration.card, fun j => block_embed (height_bound_embedding_conditions_and_enumeration.equivFin.symm j), fun c hc => ?_⟩
  have hq' : qc c ∈ Submodule.span (MvPolynomial m.κ algebraic_closure_Q_in_C) (height_bound_embedding_conditions_and_enumeration : Set _) :=
    Submodule.span_mono (fun t ht => Finset.mem_biUnion.2 ⟨c, hc, ht⟩) (hqc c hc)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hq'
  refine ⟨derivation_vanishes_on_k0 c, fun j => MvPolynomial.aeval m.z (f (height_bound_embedding_conditions_and_enumeration.equivFin.symm j).1), fun j => ?_, ?_⟩
  · exact (m.full _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  · have h1 := congrArg (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z) (transition_matrix c hc)
    rw [map_add, RingHom.mem_ker.1 (hpc c hc), zero_add, ← hf, map_pow, MvPolynomial.aeval_monomial, map_one,
      one_mul, map_sum] at h1
    unfold structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var
    rw [← h1, ← Finset.sum_coe_sort height_bound_embedding_conditions_and_enumeration, ← (height_bound_embedding_conditions_and_enumeration.equivFin.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    show MvPolynomial.aeval m.z (height_bound_embedding_conditions_and_enumeration.equivFin.symm j).1 = u (block_embed (height_bound_embedding_conditions_and_enumeration.equivFin.symm j))
    rw [← hPx, hxt]

theorem unit_in_valuation_ring_frame_derivation_lift (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (a : extended_chart_data m n) : a.u ∈ T.span_implies m.Γ := by
  obtain ⟨-, c, -, u', hu, hsub⟩ := a.hu
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : Subring.closure (algebraMap algebraic_closure_Q_in_C T.R '' (a.cs : Set algebraic_closure_Q_in_C) ∪ Set.range m.z) ≤
      (Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hu' : u' ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation (hsub (Set.mem_insert _ _))
  have left_kernel_of_one_minus_eps : m.J a.I ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz : ∀ i, m.z i ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have h_nat_degree_bound_3 : m.monomial_two_var c ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := by
    unfold structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var; rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _
  rw [hu]
  exact (m.full _).2 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hz _) left_kernel_of_one_minus_eps) h_nat_degree_bound_3) hu')

theorem bound_on_degree (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (a : extended_chart_data m n) (x : T.X) (hx : T.ev x a.u ≠ 0)
    (norm_nonneg_z : T.ev x (m.z (a.I 0)) ≠ 0) : a.A ≤ valuation_subring_frame_derivation_lift_2 T m.Γ x := by
  have one_point_weighted_sum_probabilistic_independence_bounds := nonvanishing_evaluation_implies_nonzero_embedding norm_nonneg_z
  have hfz : ∀ i, m.z i ∈ T.span_implies m.Γ := fun i γ hγ => rho_fixes_z_elements m hγ i
  have det_nonzero : T.cyclic_vector_property_cartan_subalgebra_spectral a.e (m.z (a.I 0) ^ a.e) := by have h := homogeneous_pow (m.integer_matrix_one (a.I 0)) a.e; rwa [one_mul] at h
  have h_subspace_bound_3 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap algebraic_closure_Q_in_C T.R q)) '' (a.cs : Set algebraic_closure_Q_in_C) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆ ((valuation_subring_frame_derivation_lift_2 T m.Γ x).map T.φ : Set T.Ω) := by
    rintro y (rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨V, hV⟩ := RingHom.mem_range.1 ((T.range_characterization_of_embedding (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u)).2
        ⟨a.e, _, a.u, det_nonzero, a.hu.1, by rw [map_pow]⟩)
      refine Subring.mem_map.2 ⟨V, ⟨T.ev x (m.z (a.I 0) ^ a.e) / T.ev x a.u, a.e, m.z (a.I 0) ^ a.e,
        subgroup_mem_pow_closed (hfz _) _, a.u, unit_in_valuation_ring_frame_derivation_lift m a, det_nonzero, a.hu.1, hx, ?_, div_mul_cancel₀ _ hx⟩, hV⟩
      rw [hV, div_mul_cancel₀ _ (nonvanishing_evaluation_implies_nonzero_embedding hx), map_pow]
    · exact Subring.mem_map.2 ⟨phi_ring_hom T q, ⟨T.ev x (algebraMap algebraic_closure_Q_in_C T.R q), 0, algebraMap algebraic_closure_Q_in_C T.R q,
        fun γ _ => AlgEquiv.commutes _ _, 1, subgroup_mem_one, algebra_map_is_homogeneous_zero_frame_derivation_lift_2 q, one_is_homogeneous_zero_frame_derivation_lift_2, by simp,
        by rw [phi_of_construction, map_one, mul_one], by rw [map_one, mul_one]⟩, phi_of_construction q⟩
    · exact Subring.mem_map.2 ⟨preimage_under_phi m (a.I 0) i, ⟨T.ev x (m.z i) / T.ev x (m.z (a.I 0)), 1, m.z i, hfz i,
        m.z (a.I 0), hfz _, m.integer_matrix_one i, m.integer_matrix_one _, norm_nonneg_z, by rw [phi_of_preimage_equals_ratio, div_mul_cancel₀ _ one_point_weighted_sum_probabilistic_independence_bounds], div_mul_cancel₀ _ norm_nonneg_z⟩,
        phi_of_preimage_equals_ratio m (a.I 0) i⟩
  intro f hf
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, hf, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 h_subspace_bound_3) h1)
  rwa [← T.φ.injective hbf]

theorem existence_epsilon (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (a : extended_chart_data m n) (x : T.X) (hx : T.ev x a.u ≠ 0) : ∃ ε, a.shift_le_x x ε := by
  have norm_nonneg_z : T.ev x (m.z (a.I 0)) ≠ 0 := by
    obtain ⟨-, c, -, u', hu, -⟩ := a.hu
    rw [hu, map_mul, map_mul, map_mul] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have a_jl_decomposition := bound_on_degree m a x hx norm_nonneg_z
  exact ⟨(valuation_ring_to_complex_frame_derivation_lift T m.Γ x).comp (Subring.inclusion a_jl_decomposition), hx, fun f => valuation_ring_to_complex_satisfies_val (Subring.inclusion a_jl_decomposition f)⟩

theorem finite_type_over_int (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (a : extended_chart_data m n) : Algebra.FiniteType ℤ a.A := by
  classical
  have hfin : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap algebraic_closure_Q_in_C T.R q)) '' (a.cs : Set algebraic_closure_Q_in_C) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))).Finite :=
    ((a.cs.finite_toSet.image _).union (Set.finite_range _)).insert _
  have hgr : ∀ y : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap algebraic_closure_Q_in_C T.R q)) '' (a.cs : Set algebraic_closure_Q_in_C) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0))) : Set T.Ω), ∃ b : a.A, T.φ b = y.1 := fun y => by
    have h1 : y.1 ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure y.2
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    exact ⟨⟨b, hb⟩, hby⟩
  choose g hg using hgr
  haveI := hfin.to_subtype
  refine ⟨⟨(Set.finite_range g).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, f.2, rfl⟩
  rw [a.hA] at h1
  have h2 := (Subring.closure_le (t := (Algebra.adjoin ℤ (Set.range g)).toSubring.map (T.φ.comp a.A.subtype))).2
    (fun y hy => Subring.mem_map.2 ⟨g ⟨y, hy⟩, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩) h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 h2
  have b_eq_f : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← b_eq_f]
  exact hb

theorem extend_ring_hom_to_complex_frame_derivation_lift {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (ε : R →+* ℂ) : ∃ η : S →+* ℂ, ∀ r, η (algebraMap R S r) = ε r := by
  haveI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ε) ⊥ (by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [hinj (hr.trans (map_zero _).symm)]
    exact Ideal.zero_mem _)
  have h_prime_le : Q.comap (algebraMap R S) = RingHom.ker ε := hQP
  let h_extra_14 : R ⧸ Q.comap (algebraMap R S) →+* ℂ :=
    Ideal.Quotient.lift _ ε (fun r hr => by rw [h_prime_le] at hr; exact hr)
  have h_free_module_equiv : Function.Injective h_extra_14 :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [h_prime_le])
  letI : Algebra (R ⧸ Q.comap (algebraMap R S)) ℂ := h_extra_14.toAlgebra
  haveI : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 h_free_module_equiv
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  let g := IsAlgClosed.lift (R := R ⧸ Q.comap (algebraMap R S)) (S := S ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
  rfl

theorem automorphism_fixing_image (τ : algebraic_closure_Q_in_C →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ q : algebraic_closure_Q_in_C, σ (τ q) = q := by
  have hmem : ∀ q : algebraic_closure_Q_in_C, τ q ∈ algebraic_closure_Q_in_C := fun q => by
    have h1 : IsAlgebraic ℚ (q : ℂ) := (mem_algebraicClosure_iff.1 q.2)
    have h2 : IsAlgebraic ℚ q := (Algebra.IsAlgebraic.isAlgebraic q)
    exact mem_algebraicClosure_iff.2 (h2.algHom τ.toRatAlgHom)
  let f_i_nonzero : algebraic_closure_Q_in_C →+* algebraic_closure_Q_in_C :=
    { toFun := fun q => ⟨τ q, hmem q⟩, map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ a b),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ a b) }
  let f : algebraic_closure_Q_in_C →ₐ[ℚ] algebraic_closure_Q_in_C := f_i_nonzero.toRatAlgHom
  have hf : ∀ q, ((f q : algebraic_closure_Q_in_C) : ℂ) = τ q := fun q => rfl
  let τ' : algebraic_closure_Q_in_C ≃ₐ[ℚ] algebraic_closure_Q_in_C := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis algebraic_closure_Q_in_C ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis (K := ℂ) _ hs
  let product_triple_homomorphism : Algebra.adjoin algebraic_closure_Q_in_C (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin algebraic_closure_Q_in_C (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ'.symm.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ product_triple_homomorphism, fun q => ?_⟩
  have h1 : τ q = algebraMap (Algebra.adjoin algebraic_closure_Q_in_C (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap algebraic_closure_Q_in_C (Algebra.adjoin algebraic_closure_Q_in_C (Set.range ((↑) : s → ℂ))) (τ' q)) := by
    rw [← hf q]; rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : product_triple_homomorphism (algebraMap algebraic_closure_Q_in_C _ (τ' q)) = algebraMap algebraic_closure_Q_in_C (Algebra.adjoin algebraic_closure_Q_in_C (Set.range ((↑) : s → ℂ))) q := by
    simp only [product_triple_homomorphism, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
    exact τ'.symm_apply_apply q
  rw [h2]; rfl


theorem homogeneous_polynomial_representation_frame_derivation_lift (m : T.main_structure_graded_algebra_evaluation_complex) {j : ℕ} {f : T.R} (hf : f ∈ T.span_implies m.Γ) (bilinear_form_action_on_basis : T.cyclic_vector_property_cartan_subalgebra_spectral j f) :
    ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := homogeneous_decomposition_unique bilinear_form_action_on_basis (fun i => aeval_homogeneous_is_homogeneous m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def eval_hom_at_variable (m : T.main_structure_graded_algebra_evaluation_complex) (i0 : m.κ) : MvPolynomial m.κ algebraic_closure_Q_in_C →+* T.F :=
  MvPolynomial.eval₂Hom (phi_ring_hom T) (fun l => preimage_under_phi m i0 l)

theorem phi_eval_hom_formula (m : T.main_structure_graded_algebra_evaluation_complex) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ algebraic_closure_Q_in_C}
    (hP : P.IsHomogeneous j) : T.φ (eval_hom_at_variable m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (phi_ring_hom T) = T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R) := RingHom.ext fun q => phi_of_construction q
  have hu' : (T.φ ∘ fun l => preimage_under_phi m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, phi_of_preimage_equals_ratio, div_eq_inv_mul]
  rw [eval_hom_at_variable, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', eval2_homogeneous_scaling_frame_derivation_lift_2 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]



theorem integral_closure_extension_frame_derivation_lift {F : Type} [Field F] (box_theta_transform : algebraic_closure_Q_in_C →+* F) (A : Subring F) (ε : A →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (ι : S →+* F) (j : A →+* S) (θ : S →+* ℂ) (σ : ℂ ≃+* ℂ),
      Function.Injective ι ∧ (∀ a, ι (j a) = a.1) ∧ (∀ a, θ (j a) = σ (ε a)) ∧
      ∀ q : algebraic_closure_Q_in_C, IsIntegral ℤ q → ∃ s, ι s = box_theta_transform q ∧ θ s = q := by
  classical
  let C : Set F := box_theta_transform '' {q | IsIntegral ℤ q}
  let S0 : Subalgebra A F := Algebra.adjoin A C
  have integral_elements : ∀ y ∈ C, IsIntegral A y := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : IsIntegral ℤ (box_theta_transform q) := hq.map box_theta_transform.toIntAlgHom
    exact h1.tower_top
  haveI : Algebra.IsIntegral A S0 := Algebra.IsIntegral.adjoin integral_elements
  have hinj : Function.Injective (algebraMap A S0) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨η, hη⟩ := extend_ring_hom_to_complex_frame_derivation_lift (R := A) (S := S0) hinj ε
  let O := integralClosure ℤ algebraic_closure_Q_in_C
  have hO : ∀ q : O, box_theta_transform (algebraMap O algebraic_closure_Q_in_C q) ∈ S0 := fun q => Algebra.subset_adjoin ⟨q.1, q.2, rfl⟩
  let kappa_witness : O →+* S0 := (box_theta_transform.comp (algebraMap O algebraic_closure_Q_in_C)).codRestrict S0 hO
  let g : O →+* ℂ := η.comp kappa_witness
  have hk : RingHom.ker g = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ) (by
    ext n
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, eq_intCast, map_intCast,
      Int.cast_eq_zero])
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).2 hk
  haveI : Algebra.IsAlgebraic ℤ algebraic_closure_Q_in_C := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := algebraic_closure_Q_in_C)).mpr inferInstance
  haveI : IsFractionRing O algebraic_closure_Q_in_C := integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := algebraic_closure_Q_in_C)
    (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
  let τ : algebraic_closure_Q_in_C →+* ℂ := IsFractionRing.lift hg
  obtain ⟨σ, hσ⟩ := automorphism_fixing_image τ
  refine ⟨S0, inferInstance, S0.val.toRingHom, algebraMap A S0, σ.toRingHom.comp η, σ, Subtype.val_injective,
    fun a => rfl, fun a => by simp [hη], fun q hq => ⟨⟨box_theta_transform q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩, rfl, ?_⟩⟩
  have h1 : τ (algebraMap O algebraic_closure_Q_in_C ⟨q, hq⟩) = g ⟨q, hq⟩ := IsFractionRing.lift_algebraMap hg _
  have h2 : g ⟨q, hq⟩ = η ⟨box_theta_transform q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩ := rfl
  show σ (η _) = _
  rw [← h2, ← h1]
  exact hσ q

theorem algebraic_closure_Q_is_algebraic_over_integers : Algebra.IsAlgebraic ℤ algebraic_closure_Q_in_C :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := algebraic_closure_Q_in_C)).mpr inferInstance

theorem ring_hom_agreement_on_integral_elements {F S : Type} [Field F] [CommRing S] (box_theta_transform : algebraic_closure_Q_in_C →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hι : Function.Injective ι) (hint : ∀ q : algebraic_closure_Q_in_C, IsIntegral ℤ q → ∃ s, ι s = box_theta_transform q ∧ θ s = q)
    (q : algebraic_closure_Q_in_C) (s : S) (hs : ι s = box_theta_transform q) : θ s = q := by
  haveI := algebraic_closure_Q_is_algebraic_over_integers
  obtain ⟨y, hy, fr_implies_property⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) q).exists_integral_multiple
  obtain ⟨s', hs', h_theta_4⟩ := hint _ fr_implies_property
  have h1 : ι ((y : S) * s) = ι s' := by rw [map_mul, map_intCast, hs, hs', zsmul_eq_mul, map_mul, map_intCast]
  have h2 := congrArg θ (hι h1)
  rw [map_mul, map_intCast, h_theta_4, zsmul_eq_mul] at h2
  have h3 : (((y : algebraic_closure_Q_in_C) * q : algebraic_closure_Q_in_C) : ℂ) = (y : ℂ) * (q : ℂ) := by push_cast; rfl
  rw [h3] at h2
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy) h2

theorem denominator_clearing_for_multivariate_polynomials {F S κ : Type} [Field F] [CommRing S] [Fintype κ] (box_theta_transform : algebraic_closure_Q_in_C →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hint : ∀ q : algebraic_closure_Q_in_C, IsIntegral ℤ q → ∃ s, ι s = box_theta_transform q ∧ θ s = q) (u : κ → S) (P : MvPolynomial κ algebraic_closure_Q_in_C) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * MvPolynomial.eval₂ box_theta_transform (ι ∘ u) P ∧
      θ s = N * MvPolynomial.aeval (θ ∘ u) P := by
  classical
  haveI := algebraic_closure_Q_is_algebraic_over_integers
  obtain ⟨N, hN, h_norm_bound_23⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (P.support.image fun c => P.coeff c)
  choose! sf mem_span_singleton_2 h_sf_choice using hint
  refine ⟨N, hN, ∑ c ∈ P.support, sf (N • P.coeff c) * ∏ l, u l ^ c l, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := h_norm_bound_23 _ (Finset.mem_image_of_mem _ hc)
    rw [map_mul, mem_span_singleton_2 _ hi]
    simp only [map_prod, map_pow, zsmul_eq_mul, map_mul, map_intCast, Function.comp_apply]
    ring
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := h_norm_bound_23 _ (Finset.mem_image_of_mem _ hc)
    have h3 : ((N • P.coeff c : algebraic_closure_Q_in_C) : ℂ) = (N : ℂ) * algebraMap algebraic_closure_Q_in_C ℂ (P.coeff c) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [map_mul, h_sf_choice _ hi, h3]
    simp only [map_prod, map_pow, Function.comp_apply]
    ring


theorem ring_hom_uniqueness_on_generators (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (a : extended_chart_data m n) (f1 f2 : a.A →+* ℂ)
    (hV : ∀ b : a.A, T.φ b = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u → f1 b = f2 b)
    (hc : ∀ q ∈ a.cs, ∀ b : a.A, T.φ b = T.ι (algebraMap algebraic_closure_Q_in_C T.R q) → f1 b = f2 b)
    (hz : ∀ i, ∀ b : a.A, T.φ b = T.ι (m.z i) / T.ι (m.z (a.I 0)) → f1 b = f2 b) : f1 = f2 := by
  have h_subspace_bound_3 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap algebraic_closure_Q_in_C T.R q)) '' (a.cs : Set algebraic_closure_Q_in_C) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆
      (((f1.eqLocus f2).map (T.φ.comp a.A.subtype) : Subring T.Ω) : Set T.Ω) := by
    intro y hy
    have h1 : y ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure hy
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    refine Subring.mem_map.2 ⟨⟨b, hb⟩, ?_, hby⟩
    show f1 ⟨b, hb⟩ = f2 ⟨b, hb⟩
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
    · exact hV _ hby
    · exact hc q hq _ hby
    · exact hz i _ hby
  ext f
  have h1 : T.φ f.1 ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f.1, f.2, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 h_subspace_bound_3) h1)
  have b_eq_f : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← b_eq_f]
  exact hb

theorem existence_of_field_isomorphism_extension (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (a : extended_chart_data m n) (hu0 : a.u ≠ 0) (ε : a.A →+* ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.shift_le_x x (σ.toRingHom.comp ε) := by
  classical
  obtain ⟨S, _, ι, j, θ, σ, hι, iota_m_ne_zero, h_coeff_eq_neg, hint⟩ := integral_closure_extension_frame_derivation_lift (phi_ring_hom T) a.A ε
  have hcst := ring_hom_agreement_on_integral_elements (phi_ring_hom T) ι θ hι hint
  obtain ⟨h_u_fourth_bound, c, hc, u', hu, hsub⟩ := a.hu
  have z_component_nonzero : m.z (a.I 0) ≠ 0 := by
    intro h; apply hu0; rw [hu, h, zero_mul, zero_mul, zero_mul]
  have one_point_weighted_sum_probabilistic_independence_bounds : T.ι (m.z (a.I 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 z_component_nonzero
  have hU : T.ι a.u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hu0
  have hul : ∀ l, preimage_under_phi m (a.I 0) l ∈ a.A := fun l => by
    have h1 : T.ι (m.z l) / T.ι (m.z (a.I 0)) ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective (hbe.trans (phi_of_preimage_equals_ratio m (a.I 0) l).symm)]
  let uS : m.κ → S := fun l => j ⟨preimage_under_phi m (a.I 0) l, hul l⟩
  let W : m.κ → ℂ := θ ∘ uS
  have h_obtained_13 : (ι ∘ uS) = fun l => preimage_under_phi m (a.I 0) l := funext fun l => iota_m_ne_zero _
  have complex_sign_to_zmod2 : ∀ P, ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * eval_hom_at_variable m (a.I 0) P ∧ θ s = N * MvPolynomial.aeval W P := by
    intro P
    obtain ⟨N, hN, s, h1, h2⟩ := denominator_clearing_for_multivariate_polynomials (phi_ring_hom T) ι θ hint uS P
    exact ⟨N, hN, s, by rw [h1, h_obtained_13]; rfl, h2⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P, eval_hom_at_variable m (a.I 0) P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    obtain ⟨N, hN, s, h1, h2⟩ := complex_sign_to_zmod2 P
    rw [hP, mul_zero, ← map_zero ι] at h1
    rw [hι h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Int.cast_ne_zero.2 hN)
  have hrel : ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    have hsum : (0 : T.R) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, -⟩ := homogeneous_decomposition_unique (zero_is_homogeneous_frame_derivation_lift_2 0)
      (fun i => aeval_homogeneous_is_homogeneous m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun i hi => house_zero_eq_zero_house_function_and_theta_polynomials _ ?_
    have h2 := h1 i hi
    rw [ite_self] at h2
    apply T.φ.injective
    rw [phi_eval_hom_formula m (a.I 0) one_point_weighted_sum_probabilistic_independence_bounds (MvPolynomial.homogeneousComponent_isHomogeneous i P), h2, map_zero, zero_div, map_zero]
  obtain ⟨polynomial_growth_bound_approximation_growth_bounds, hPe, poly_growth⟩ := homogeneous_polynomial_representation_frame_derivation_lift m (unit_in_valuation_ring_frame_derivation_lift m a) h_u_fourth_bound
  obtain ⟨V, dvr_unique, h_phi_eq⟩ : ∃ V ∈ a.A, T.φ V = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u := by
    have h1 : T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert _ _)
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    exact ⟨b, hb, hbe⟩
  have h_has_good_limit_3 : V * eval_hom_at_variable m (a.I 0) polynomial_growth_bound_approximation_growth_bounds = 1 := T.φ.injective (by
    rw [map_mul, h_phi_eq, phi_eval_hom_formula m (a.I 0) one_point_weighted_sum_probabilistic_independence_bounds hPe, poly_growth, map_one]
    field_simp)
  have aeval_eq_one : θ (j ⟨V, dvr_unique⟩) * MvPolynomial.aeval W polynomial_growth_bound_approximation_growth_bounds = 1 := by
    obtain ⟨N, hN, s, h1, h2⟩ := complex_sign_to_zmod2 polynomial_growth_bound_approximation_growth_bounds
    have h3 : ι (j ⟨V, dvr_unique⟩ * s) = ι (N : S) := by
      rw [map_mul, iota_m_ne_zero, h1, map_intCast]
      show V * ((N : T.F) * eval_hom_at_variable m (a.I 0) polynomial_growth_bound_approximation_growth_bounds) = N
      rw [mul_left_comm, h_has_good_limit_3, mul_one]
    have h4 := congrArg θ (hι h3)
    rw [map_mul, h2, map_intCast, mul_left_comm] at h4
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (h4.trans (mul_one _).symm)
  have pe_nonneg : MvPolynomial.aeval W polynomial_growth_bound_approximation_growth_bounds ≠ 0 := right_ne_zero_of_mul_eq_one aeval_eq_one
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : Subring.closure (algebraMap algebraic_closure_Q_in_C T.R '' (a.cs : Set algebraic_closure_Q_in_C) ∪ Set.range m.z) ≤
      (Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have coefficients_realizable_as_mvpolynomials : ∀ y ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z), ∃ Q : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z Q = y := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact (AlgHom.mem_range _).1 hy
  obtain ⟨bad_prime_condition, h_q_plus_one_bound⟩ := coefficients_realizable_as_mvpolynomials _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation (hsub (Set.mem_insert _ _)))
  obtain ⟨matrix_auxiliary_linear_relation_existence, card_lower_bound_3⟩ := coefficients_realizable_as_mvpolynomials _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have surj_witness_2 : MvPolynomial.aeval m.z (MvPolynomial.X (a.I 0) * matrix_auxiliary_linear_relation_existence * MvPolynomial.monomial c 1 * bad_prime_condition) = a.u := by
    rw [hu, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, h_q_plus_one_bound, card_lower_bound_3, MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
  have h_mul_le_mul : MvPolynomial.aeval W (MvPolynomial.X (a.I 0) * matrix_auxiliary_linear_relation_existence * MvPolynomial.monomial c 1 * bad_prime_condition) =
      MvPolynomial.aeval W polynomial_growth_bound_approximation_growth_bounds := by
    have h1 := hrel (MvPolynomial.X (a.I 0) * matrix_auxiliary_linear_relation_existence * MvPolynomial.monomial c 1 * bad_prime_condition - polynomial_growth_bound_approximation_growth_bounds)
      (by rw [map_sub, surj_witness_2, poly_growth, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have h_nat_degree_bound_3 : ∀ i ∈ c.support, W i ≠ 0 := by
    have h1 := h_mul_le_mul ▸ pe_nonneg
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul] at h1
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    intro i hi h
    rw [Finsupp.prod_ne_zero_iff] at h2
    exact h2 i hi (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
  obtain ⟨x, hx⟩ := (m.special_mu_set W).2 ⟨⟨c, hc, h_nat_degree_bound_3⟩, hrel⟩
  have eval_sigma_eq : ∀ P, T.ev x (MvPolynomial.aeval m.z P) = MvPolynomial.aeval W P := fun P => by
    rw [ev_aeval_commute_frame_derivation_lift, hx]
  have hxu : T.ev x a.u ≠ 0 := by rw [← poly_growth, eval_sigma_eq]; exact pe_nonneg
  have hWx : ∀ i, W i = T.ev x (m.z i) := fun i => congrFun hx i
  have h_w_nonneg : W (a.I 0) = 1 := by
    have h1 : preimage_under_phi m (a.I 0) (a.I 0) = 1 := T.φ.injective (by rw [phi_of_preimage_equals_ratio, div_self one_point_weighted_sum_probabilistic_independence_bounds, map_one])
    have h2 : (⟨preimage_under_phi m (a.I 0) (a.I 0), hul _⟩ : a.A) = 1 := Subtype.ext h1
    show θ (j ⟨_, hul _⟩) = 1
    rw [h2, map_one, map_one]
  have hx0 : T.ev x (m.z (a.I 0)) = 1 := by rw [← hWx, h_w_nonneg]
  have norm_nonneg_z : T.ev x (m.z (a.I 0)) ≠ 0 := by rw [hx0]; exact one_ne_zero
  have a_jl_decomposition := bound_on_degree m a x hxu norm_nonneg_z
  have hfz : ∀ i, m.z i ∈ T.span_implies m.Γ := fun i γ hγ => rho_fixes_z_elements m hγ i
  have key : ∀ b : a.A, Val m.Γ x b.1 (σ (ε b)) →
      ((valuation_ring_to_complex_frame_derivation_lift T m.Γ x).comp (Subring.inclusion a_jl_decomposition)) b = (σ.toRingHom.comp ε) b :=
    fun b hb => val_unique_frame_derivation_lift (valuation_ring_to_complex_satisfies_val (Subring.inclusion a_jl_decomposition b)) hb
  have heq : (valuation_ring_to_complex_frame_derivation_lift T m.Γ x).comp (Subring.inclusion a_jl_decomposition) = σ.toRingHom.comp ε := by
    refine ring_hom_uniqueness_on_generators m a _ _ (fun b hb => key b ?_) (fun q hq b hb => key b ?_) (fun i b hb => key b ?_)
    · have le_valuation_subring : b = ⟨V, dvr_unique⟩ := Subtype.ext (T.φ.injective (hb.trans h_phi_eq.symm))
      have det_nonzero : T.cyclic_vector_property_cartan_subalgebra_spectral a.e (m.z (a.I 0) ^ a.e) := by have h := homogeneous_pow (m.integer_matrix_one (a.I 0)) a.e; rwa [one_mul] at h
      refine ⟨a.e, _, subgroup_mem_pow_closed (hfz _) _, a.u, unit_in_valuation_ring_frame_derivation_lift m a, det_nonzero, h_u_fourth_bound, hxu, ?_, ?_⟩
      · rw [hb, div_mul_cancel₀ _ hU, map_pow]
      · rw [← h_coeff_eq_neg, le_valuation_subring, ← poly_growth, eval_sigma_eq, aeval_eq_one, map_pow, hx0, one_pow]
    · have hbq : b.1 = phi_ring_hom T q := T.φ.injective (hb.trans (phi_of_construction q).symm)
      have hθ : θ (j b) = q := hcst q (j b) (by rw [iota_m_ne_zero]; exact hbq)
      refine ⟨0, algebraMap algebraic_closure_Q_in_C T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, subgroup_mem_one, algebra_map_is_homogeneous_zero_frame_derivation_lift_2 q, one_is_homogeneous_zero_frame_derivation_lift_2,
        by rw [map_one]; exact one_ne_zero, by rw [hb, map_one, mul_one], ?_⟩
      rw [← h_coeff_eq_neg, hθ, map_one, mul_one, AlgHom.commutes]
      rfl
    · have hbu : b = ⟨preimage_under_phi m (a.I 0) i, hul i⟩ :=
        Subtype.ext (T.φ.injective (hb.trans (phi_of_preimage_equals_ratio m (a.I 0) i).symm))
      refine ⟨1, m.z i, hfz i, m.z (a.I 0), hfz _, m.integer_matrix_one i, m.integer_matrix_one _, norm_nonneg_z, by rw [hb, div_mul_cancel₀ _ one_point_weighted_sum_probabilistic_independence_bounds], ?_⟩
      rw [← h_coeff_eq_neg, hbu, hx0, mul_one]
      exact hWx i
  refine ⟨σ, x, hxu, fun f => ?_⟩
  have h := RingHom.congr_fun heq f
  rw [← h]
  exact valuation_ring_to_complex_satisfies_val (Subring.inclusion a_jl_decomposition f)

end h_section_70

theorem ring_homomorphism_height_transfer_frame_derivation_lift : hodge_locus_property := fun T m n =>
  ⟨fun a => ⟨finite_type_over_int m a, existence_epsilon m a, fun hu0 ε => existence_of_field_isomorphism_extension m a hu0 ε⟩, fun u hu => existence_linear_combination m u hu⟩

end almost_complex_lattice_automorphic.evaluation_subspace
