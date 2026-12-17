import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace

open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C parabolic_automorphism_structure)

section h_section_6
variable {T : structure_equiv_lift}

theorem homogeneous_degree_char {j : ℕ} {f : T.R} : T.cyclic_vector_property_cartan_subalgebra_spectral j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem zero_is_homogeneous_frame_derivation_lift_3 (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j 0 := homogeneous_degree_char.2 fun s x => by simp

theorem one_is_homogeneous_zero_frame_derivation_lift_3 : T.cyclic_vector_property_cartan_subalgebra_spectral 0 1 := homogeneous_degree_char.2 fun s x => by simp

theorem algebra_map_is_homogeneous_zero_frame_derivation_lift_3 (q : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R q) := homogeneous_degree_char.2 fun s x => by simp

theorem homogeneous_mul_degree_add {i j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral i f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral (i + j) (f * g) :=
  homogeneous_degree_char.2 fun s x => by rw [map_mul, map_mul, homogeneous_degree_char.1 hf s x, homogeneous_degree_char.1 hg s x, pow_add]; ring

theorem homogeneous_add_degree_same {j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral j (f + g) :=
  homogeneous_degree_char.2 fun s x => by rw [map_add, map_add, homogeneous_degree_char.1 hf s x, homogeneous_degree_char.1 hg s x]; ring

theorem homogeneous_neg_degree_same {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (-f) :=
  homogeneous_degree_char.2 fun s x => by rw [map_neg, map_neg, homogeneous_degree_char.1 hf s x]; ring

theorem homogeneous_pow_degree_mul_frame_derivation_lift {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (one_is_homogeneous_zero_frame_derivation_lift_3 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact homogeneous_mul_degree_add ih hf

theorem ev_zero_implies_eq_zero {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn algebraic_closure_Q_in_C id ({f} : Set T.R) := (linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem polynomial_coefficient_uniqueness_frame_derivation_lift_2 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem valuation_sum_decomposition_frame_derivation_lift_2 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply polynomial_coefficient_uniqueness_frame_derivation_lift_2 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := homogeneous_degree_char.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [homogeneous_degree_char.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => ev_zero_implies_eq_zero fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply ev_zero_implies_eq_zero; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply ev_zero_implies_eq_zero; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem valuation_cancellation_frame_derivation_lift {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) (h_sum_le_tower : T.cyclic_vector_property_cartan_subalgebra_spectral (l + j) (a * g)) : T.cyclic_vector_property_cartan_subalgebra_spectral l a := by
  obtain ⟨N, c, hc, ha⟩ := T.to_onnf_abbrev a
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi zero_set_degree_bound_degree_bounds_and_linear_dependence
    have hm : c i * g = 0 := by
      apply ev_zero_implies_eq_zero; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (polynomial_coefficient_uniqueness_frame_derivation_lift_2 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg zero_set_degree_bound_degree_bounds_and_linear_dependence, zero_mul]
        · intro s hs
          have e1 := homogeneous_degree_char.1 h_sum_le_tower (Units.mk0 s hs) x
          have e2 := homogeneous_degree_char.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have g_inverse_lipschitz : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [homogeneous_degree_char.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := g_inverse_lipschitz
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi zero_set_degree_bound_degree_bounds_and_linear_dependence => house_zero_eq_zero_house_function_and_theta_polynomials i hi zero_set_degree_bound_degree_bounds_and_linear_dependence)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => house_zero_eq_zero_house_function_and_theta_polynomials i hi (fun h => hl (h ▸ hi)))]
    exact zero_is_homogeneous_frame_derivation_lift_3 l

theorem valuation_set_mul_closed_frame_derivation_lift_2 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.span_implies A) (hg : g ∈ T.span_implies A) : f * g ∈ T.span_implies A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem valuation_set_add_closed_frame_derivation_lift_2 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.span_implies A) (hg : g ∈ T.span_implies A) : f + g ∈ T.span_implies A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem valuation_set_neg_closed_frame_derivation_lift_2 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.span_implies A) : -f ∈ T.span_implies A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem valuation_set_contains_one_frame_derivation_lift_2 {A : Subgroup T.G} : (1 : T.R) ∈ T.span_implies A := fun γ _ => map_one _
theorem valuation_set_contains_zero_frame_derivation_lift_2 {A : Subgroup T.G} : (0 : T.R) ∈ T.span_implies A := fun γ _ => map_zero _
theorem valuation_set_pow_closed_frame_derivation_lift_2 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.span_implies A) (n : ℕ) : f ^ n ∈ T.span_implies A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem valuation_set_bot_trivial (f : T.R) : f ∈ T.span_implies ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem valuation_value_unique_frame_derivation_lift_2 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem valuation_additive_frame_derivation_lift {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_at_7, h_c_bound_2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, valuation_set_add_closed_frame_derivation_lift_2 (valuation_set_mul_closed_frame_derivation_lift_2 hf hg') (valuation_set_mul_closed_frame_derivation_lift_2 hf' hg), g * g', valuation_set_mul_closed_frame_derivation_lift_2 hg hg',
    homogeneous_add_degree_same (homogeneous_mul_degree_add bilinear_form_action_on_basis h_c_bound_2) (by rw [add_comm]; exact homogeneous_mul_degree_add h_diff_at_7 eigenvalue_equation_for_P_e), homogeneous_mul_degree_add eigenvalue_equation_for_P_e h_c_bound_2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem valuation_multiplicative_frame_derivation_lift {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_at_7, h_c_bound_2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', valuation_set_mul_closed_frame_derivation_lift_2 hf hf', g * g', valuation_set_mul_closed_frame_derivation_lift_2 hg hg', homogeneous_mul_degree_add bilinear_form_action_on_basis h_diff_at_7, homogeneous_mul_degree_add eigenvalue_equation_for_P_e h_c_bound_2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem valuation_neg_frame_derivation_lift {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  refine ⟨j, -f, valuation_set_neg_closed_frame_derivation_lift_2 hf, g, hg, homogeneous_neg_degree_same bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem valuation_zero_frame_derivation_lift : Val A x (0 : T.F) 0 :=
  ⟨0, 0, valuation_set_contains_zero_frame_derivation_lift_2, 1, valuation_set_contains_one_frame_derivation_lift_2, zero_is_homogeneous_frame_derivation_lift_3 0, one_is_homogeneous_zero_frame_derivation_lift_3, by simp, by simp, by simp⟩

theorem valuation_one_frame_derivation_lift : Val A x (1 : T.F) 1 :=
  ⟨0, 1, valuation_set_contains_one_frame_derivation_lift_2, 1, valuation_set_contains_one_frame_derivation_lift_2, one_is_homogeneous_zero_frame_derivation_lift_3, one_is_homogeneous_zero_frame_derivation_lift_3, by simp, by simp, by simp⟩

theorem val_inv_frame_derivation_lift_3 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have rational_in_zmultiples_implies_zero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply rational_in_zmultiples_implies_zero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, eigenvalue_equation_for_P_e, bilinear_form_action_on_basis, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_section_6

def val_subring (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valuation_multiplicative_frame_derivation_lift h h'⟩
  one_mem' := ⟨1, valuation_one_frame_derivation_lift⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valuation_additive_frame_derivation_lift h h'⟩
  zero_mem' := ⟨0, valuation_zero_frame_derivation_lift⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, valuation_neg_frame_derivation_lift h⟩

theorem mem_val_subring_iff {T : structure_equiv_lift} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ val_subring T A x ↔ ∃ c, Val A x a c := Iff.rfl

def val_ring_hom (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : val_subring T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := valuation_value_unique_frame_derivation_lift_2 (Classical.choose_spec (val_subring T A x).one_mem) valuation_one_frame_derivation_lift
  map_mul' a b := valuation_value_unique_frame_derivation_lift_2 (Classical.choose_spec (a * b).2) (valuation_multiplicative_frame_derivation_lift (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := valuation_value_unique_frame_derivation_lift_2 (Classical.choose_spec (val_subring T A x).zero_mem) valuation_zero_frame_derivation_lift
  map_add' a b := valuation_value_unique_frame_derivation_lift_2 (Classical.choose_spec (a + b).2) (valuation_additive_frame_derivation_lift (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem val_ring_hom_spec {T : structure_equiv_lift} {A : Subgroup T.G} {x : T.X} (a : val_subring T A x) : Val A x a.1 (val_ring_hom T A x a) :=
  Classical.choose_spec a.2

theorem exists_val_subring_and_hom (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨val_subring T A x, val_ring_hom T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, valuation_value_unique_frame_derivation_lift_2 (val_ring_hom_spec ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact val_ring_hom_spec ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv_frame_derivation_lift_3 (val_ring_hom_spec a) ha⟩

def lift_preimage {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem lift_preimage_spec {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_preimage T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def lift_ring_hom_frame_derivation_lift_3 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := lift_preimage T Ψ h
  map_one' := T.φ.injective (by rw [lift_preimage_spec, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [lift_preimage_spec, map_mul, map_mul, lift_preimage_spec, lift_preimage_spec])
  map_zero' := T.φ.injective (by rw [lift_preimage_spec, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [lift_preimage_spec, map_add, map_add, lift_preimage_spec, lift_preimage_spec])

theorem lift_ring_hom_spec_frame_derivation_lift_2 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_ring_hom_frame_derivation_lift_3 T Ψ h s) = Ψ s := lift_preimage_spec T Ψ h s

section section_scope_15
variable {T : structure_equiv_lift}

def group_action_on_omega (T : structure_equiv_lift) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem group_action_on_omega_spec (g : T.G) (r : T.R) : group_action_on_omega T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_inverse_cancel_frame_derivation_lift_2 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem group_action_omega_inverse_cancel (g : T.G) (y : T.Ω) : group_action_on_omega T g (group_action_on_omega T g⁻¹ y) = y := by
  have : ((group_action_on_omega T g).toRingHom.comp (group_action_on_omega T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [group_action_on_omega_spec, group_action_on_omega_spec, rho_inverse_cancel_frame_derivation_lift_2]
  exact congrArg (fun ψ => ψ y) this

theorem eval_group_action (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem rho_preserves_degree_bound {j : ℕ} {f : T.R} (g : T.G) (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (T.ρ g f) :=
  homogeneous_degree_char.2 fun s x => by rw [eval_group_action, eval_group_action, T.mapped_G_satisfies_condition, homogeneous_degree_char.1 hf]

theorem group_action_preserves_range (g : T.G) (a : T.F) : group_action_on_omega T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.range_characterization_of_embedding (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.range_characterization_of_embedding _).2 ⟨j, T.ρ g f, T.ρ g h, rho_preserves_degree_bound g hf, rho_preserves_degree_bound g hh, ?_⟩
  rw [ha, map_div₀, group_action_on_omega_spec, group_action_on_omega_spec]

def lifted_ring_endomorphism (T : structure_equiv_lift) (g : T.G) : T.F →+* T.F :=
  lift_ring_hom_frame_derivation_lift_3 T ((group_action_on_omega T g).toRingHom.comp T.φ) (fun a => group_action_preserves_range g a)

theorem lifted_map_commutes_with_phi (g : T.G) (a : T.F) : T.φ (lifted_ring_endomorphism T g a) = group_action_on_omega T g (T.φ a) :=
  lift_ring_hom_spec_frame_derivation_lift_2 T _ _ a

theorem valuation_equiv_under_group_action (T : structure_equiv_lift) : ∀ g : T.G, ∃ π, rho_structure g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨lifted_ring_endomorphism T g⁻¹, fun a => lifted_map_commutes_with_phi g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, bilinear_form_action_on_basis, h_is_unit_diff, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, valuation_set_bot_trivial _, T.ρ g h, valuation_set_bot_trivial _, rho_preserves_degree_bound g bilinear_form_action_on_basis, rho_preserves_degree_bound g h_is_unit_diff,
      by rwa [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action], ?_, by rw [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action]; exact hc⟩
    rw [lifted_map_commutes_with_phi] at ha
    have := congrArg (group_action_on_omega T g) ha
    rwa [map_mul, group_action_omega_inverse_cancel, group_action_on_omega_spec, group_action_on_omega_spec] at this
  · rintro ⟨j, f, -, h, -, bilinear_form_action_on_basis, h_is_unit_diff, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, valuation_set_bot_trivial _, T.ρ g⁻¹ h, valuation_set_bot_trivial _, rho_preserves_degree_bound g⁻¹ bilinear_form_action_on_basis, rho_preserves_degree_bound g⁻¹ h_is_unit_diff,
      by rwa [eval_group_action, inv_inv], ?_, by rw [eval_group_action, eval_group_action, inv_inv]; exact hc⟩
    rw [lifted_map_commutes_with_phi, ← group_action_on_omega_spec, ← group_action_on_omega_spec, ← map_mul, ha]

theorem nonzero_eval_implies_nonzero_embedding {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem ratio_of_z_values_in_range (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.range_characterization_of_embedding _).2 ⟨1, m.z l, m.z i0, m.integer_matrix_one l, m.integer_matrix_one i0, rfl⟩

def preimage_of_z_ratio (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (ratio_of_z_values_in_range m i0 l))

theorem phi_of_preimage_is_z_ratio (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.φ (preimage_of_z_ratio m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (ratio_of_z_values_in_range m i0 l))

theorem sum_of_derivations_eval_pointwise {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_expansion_in_basis_frame_derivation_lift_3 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_of_derivations_eval_pointwise]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_dual_basis_decomposition {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_expansion_in_basis_frame_derivation_lift_3 (d i) (t b)]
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
        rw [derivation_expansion_in_basis_frame_derivation_lift_3 D (t j), derivation_expansion_in_basis_frame_derivation_lift_3 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_expansion_in_basis_frame_derivation_lift_3 D a).symm

theorem existence_of_valuation_bound (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ c : local_chart_structure_nonvanishing_interpolation m T.n, c.monotone_predicate_le x := by
  obtain ⟨I, hI, -⟩ := m.derivative_injectivity x
  let t : Fin T.n → T.F := fun b => preimage_of_z_ratio m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => phi_of_preimage_is_z_ratio m (I 0) (I b.succ))
    rw [structure_equiv_lift.atom_2, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨phi_of_preimage_is_z_ratio m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_of_derivations_eval_pointwise]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3 {K : Type} [Field K] (ψ : algebraic_closure_Q_in_C →+* K) (D : Derivation ℤ K K) (q : algebraic_closure_Q_in_C) : D (ψ q) = 0 := by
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

theorem group_fixes_z_values (m : T.main_structure_graded_algebra_evaluation_complex) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem lifted_map_fixes_preimage (m : T.main_structure_graded_algebra_evaluation_complex) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : lifted_ring_endomorphism T γ (preimage_of_z_ratio m i0 l) = preimage_of_z_ratio m i0 l :=
  T.φ.injective (by rw [lifted_map_commutes_with_phi, phi_of_preimage_is_z_ratio, map_div₀, group_action_on_omega_spec, group_action_on_omega_spec, group_fixes_z_values m hγ, group_fixes_z_values m hγ])

theorem lifted_map_inverse (γ : T.G) (a : T.F) : lifted_ring_endomorphism T γ (lifted_ring_endomorphism T γ⁻¹ a) = a :=
  T.φ.injective (by rw [lifted_map_commutes_with_phi, lifted_map_commutes_with_phi, group_action_omega_inverse_cancel])

theorem derivation_preserves_gamma_invariant (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : lifted_ring_endomorphism T γ⁻¹ a = a) : lifted_ring_endomorphism T γ (d i a) = d i a := by
  have eval_exact_point_eq : ∀ b, lifted_ring_endomorphism T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [lifted_map_commutes_with_phi, ht, map_div₀, group_action_on_omega_spec, group_action_on_omega_spec, group_fixes_z_values m (inv_mem hγ), group_fixes_z_values m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => lifted_ring_endomorphism T γ (d i (lifted_ring_endomorphism T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show lifted_ring_endomorphism T γ (d i (lifted_ring_endomorphism T γ⁻¹ (a * b))) = a • lifted_ring_endomorphism T γ (d i (lifted_ring_endomorphism T γ⁻¹ b)) + b • lifted_ring_endomorphism T γ (d i (lifted_ring_endomorphism T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, lifted_map_inverse, lifted_map_inverse,
        smul_eq_mul, smul_eq_mul])
  have d_prime_eq_one : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show lifted_ring_endomorphism T γ (d i (lifted_ring_endomorphism T γ⁻¹ (t b))) = _
    rw [eval_exact_point_eq, hdt]
    split_ifs <;> simp
  have h := derivation_dual_basis_decomposition rfl t d hdt D' a
  simp only [d_prime_eq_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = lifted_ring_endomorphism T γ (d i a) := by show lifted_ring_endomorphism T γ (d i (lifted_ring_endomorphism T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem derivation_image_in_witnessed_set (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (preimage_of_z_ratio m (I 0) l) ∈ val_subring T m.Γ x := by
  set u := preimage_of_z_ratio m (I 0) l with hu
  have left_kernel_of_one_minus_eps : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have exp_nilpotent_intertiner : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_dual_basis_decomposition rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_exists_t_prime : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact phi_of_preimage_is_z_ratio m (I 0) l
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
    rw [← group_action_on_omega_spec, hr0, map_mul, group_action_on_omega_spec, m.congruence_vanishing_with_moment_data I γ hγ, ← lifted_map_commutes_with_phi,
      derivation_preserves_gamma_invariant m I t d ht hdt hγ i u (lifted_map_fixes_preimage m (inv_mem hγ) (I 0) l)]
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
    apply valuation_cancellation_frame_derivation_lift hg10 hg1
    rw [h_j_le_span, show T.k * (T.n + 1) + 1 + delta_x_expansion_sum = 1 * (T.k * (T.n + 1)) + (1 + delta_x_expansion_sum) by ring]
    exact homogeneous_mul_degree_add (homogeneous_pow_degree_mul_frame_derivation_lift (m.integer_matrix_one (I 0)) _) (homogeneous_mul_degree_add T.nu_nonzero_parabolic.2 hf1)
  have h_martingale_integral_2 : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) height_zero_real := by
    obtain ⟨delta_eq_difference, f2, g2, hf2, hg2, e2_intertwining⟩ := (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases eventually_self : g2 = 0
    · have h0 : height_zero_real = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, e2_intertwining, eventually_self, map_zero, div_zero, mul_zero]
      rw [h0]; exact zero_is_homogeneous_frame_derivation_lift_3 _
    · apply valuation_cancellation_frame_derivation_lift eventually_self hg2
      have h1 : height_zero_real * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, e2_intertwining, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 eventually_self)]
      rw [h1]; exact homogeneous_mul_degree_add h_martingale_integral_3 hf2
  exact ⟨T.ev x height_zero_real / T.ev x (m.J I), T.k * (T.n + 1) + 1, height_zero_real, h_poly_f_in_t, m.J I, m.congruence_vanishing_with_moment_data I, h_martingale_integral_2, h_martingale_integral_3, left_kernel_of_one_minus_eps,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ left_kernel_of_one_minus_eps⟩

theorem eval_homogeneous_scaling_frame_derivation_lift {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem ev_commutes_with_aeval_frame_derivation_lift_2 (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (Q : MvPolynomial m.κ algebraic_closure_Q_in_C) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem aeval_homogeneous_degree (m : T.main_structure_graded_algebra_evaluation_complex) {Q : MvPolynomial m.κ algebraic_closure_Q_in_C} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.cyclic_vector_property_cartan_subalgebra_spectral i (MvPolynomial.aeval m.z Q) := homogeneous_degree_char.2 fun s x => by
  rw [ev_commutes_with_aeval_frame_derivation_lift_2, ev_commutes_with_aeval_frame_derivation_lift_2]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [homogeneous_degree_char.1 (m.integer_matrix_one l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_homogeneous_scaling_frame_derivation_lift _ _ _ hQ]

def base_ring_to_field_hom (T : structure_equiv_lift) : algebraic_closure_Q_in_C →+* T.F :=
  lift_ring_hom_frame_derivation_lift_3 T (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R)) (fun q => (T.range_characterization_of_embedding _).2 ⟨0, algebraMap algebraic_closure_Q_in_C T.R q, 1, algebra_map_is_homogeneous_zero_frame_derivation_lift_3 q, one_is_homogeneous_zero_frame_derivation_lift_3,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem phi_of_base_ring_hom (q : algebraic_closure_Q_in_C) : T.φ (base_ring_to_field_hom T q) = T.ι (algebraMap algebraic_closure_Q_in_C T.R q) := lift_ring_hom_spec_frame_derivation_lift_2 T _ _ q

theorem derivation_preserves_valuation_frame_derivation_lift (m : T.main_structure_graded_algebra_evaluation_complex) {n : ℕ} (c : local_chart_structure_nonvanishing_interpolation m n) (x : T.X) (hx : c.monotone_predicate_le x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have main_hypothesis_bundle_instance : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have norm_nonneg_z : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have eval_nonzero_4 : T.ι (m.z (I 0)) ≠ 0 := nonzero_eval_implies_nonzero_embedding norm_nonneg_z
  have ring_aut_fixes_primitive_root : ∀ l, m.z l ∈ T.span_implies m.Γ := fun l γ hγ => group_fixes_z_values m hγ l
  have hu : ∀ l, preimage_of_z_ratio m (I 0) l ∈ val_subring T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, ring_aut_fixes_primitive_root l, m.z (I 0), ring_aut_fixes_primitive_root _, m.integer_matrix_one l, m.integer_matrix_one _, norm_nonneg_z,
      by rw [phi_of_preimage_is_z_ratio, div_mul_cancel₀ _ eval_nonzero_4], div_mul_cancel₀ _ norm_nonneg_z⟩
  have preservation : ∀ q, base_ring_to_field_hom T q ∈ val_subring T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap algebraic_closure_Q_in_C T.R q), 0, algebraMap algebraic_closure_Q_in_C T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, valuation_set_contains_one_frame_derivation_lift_2,
      algebra_map_is_homogeneous_zero_frame_derivation_lift_3 q, one_is_homogeneous_zero_frame_derivation_lift_3, by simp, by rw [phi_of_base_ring_hom, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) P ∈ val_subring T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) P) ∈ val_subring T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3 (base_ring_to_field_hom T) (d i) q]
      exact ⟨preservation q, (val_subring T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(val_subring T m.Γ x).add_mem hp.1 hq.1, (val_subring T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(val_subring T m.Γ x).mul_mem hp.1 (hu l), (val_subring T m.Γ x).add_mem
        ((val_subring T m.Γ x).mul_mem hp.1 (derivation_image_in_witnessed_set m I t d main_hypothesis_bundle_instance hdt x hx' i l)) ((val_subring T m.Γ x).mul_mem (hu l) hp.2)⟩
  have special_eigenvector : ∀ {j : ℕ} {f : T.R}, f ∈ T.span_implies m.Γ → T.cyclic_vector_property_cartan_subalgebra_spectral j f → ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C,
      T.φ (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf bilinear_form_action_on_basis
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := valuation_sum_decomposition_frame_derivation_lift_2 bilinear_form_action_on_basis (fun i => aeval_homogeneous_degree m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have h_filter_cond : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (base_ring_to_field_hom T) = T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R) := RingHom.ext fun q => phi_of_base_ring_hom q
    have hu' : (T.φ ∘ fun l => preimage_of_z_ratio m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, phi_of_preimage_is_z_ratio, div_eq_inv_mul]
    rw [h_filter_cond, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      eval_homogeneous_scaling_frame_derivation_lift _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ eval_nonzero_4)]
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := special_eigenvector hf bilinear_form_action_on_basis
  obtain ⟨Q, hQ⟩ := special_eigenvector hg eigenvalue_equation_for_P_e
  have h_ev_ne_zero : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ norm_nonneg_z
  have h_forall_x : Val m.Γ x (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, valuation_set_pow_closed_frame_derivation_lift_2 (ring_aut_fixes_primitive_root _) j, eigenvalue_equation_for_P_e, by have h := homogeneous_pow_degree_mul_frame_derivation_lift (m.integer_matrix_one (I 0)) j; rwa [one_mul] at h, h_ev_ne_zero,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ h_ev_ne_zero⟩
  have h_q_ne_bot : MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) Q ≠ 0 := by
    intro h0; apply nonzero_eval_implies_nonzero_embedding hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) Q)⁻¹ ∈ val_subring T m.Γ x :=
    ⟨_, val_inv_frame_derivation_lift_3 h_forall_x (div_ne_zero hgx h_ev_ne_zero)⟩
  have ha_mem : a ∈ val_subring T m.Γ x := ⟨z, j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) Q =
      MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j eval_nonzero_4)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (base_ring_to_field_hom T) (fun l => preimage_of_z_ratio m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ h_q_ne_bot]
    linear_combination h
  show d i a ∈ val_subring T m.Γ x
  rw [hda]
  exact (val_subring T m.Γ x).mul_mem ((val_subring T m.Γ x).sub_mem (hψ P).2 ((val_subring T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end section_scope_15

theorem valuation_instance_unconditional_frame_derivation_lift : main_axiom_system := by
  intro T
  refine ⟨exists_val_subring_and_hom T, valuation_equiv_under_group_action T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => derivation_preserves_valuation_frame_derivation_lift m c x hx i a z ha⟩⟩⟩
  · subst hn; exact existence_of_valuation_bound m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact derivation_dual_basis_decomposition rfl t d (fun i b => (ht b).2 i) D a

end almost_complex_lattice_automorphic.evaluation_subspace
