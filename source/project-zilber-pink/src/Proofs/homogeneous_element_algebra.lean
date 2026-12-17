import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace

open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C parabolic_automorphism_structure)

section section_name_102
variable {T : structure_equiv_lift}

theorem homogeneous_element_iff {j : ℕ} {f : T.R} : T.cyclic_vector_property_cartan_subalgebra_spectral j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem homogeneous_zero (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j 0 := homogeneous_element_iff.2 fun s x => by simp

theorem homogeneous_one : T.cyclic_vector_property_cartan_subalgebra_spectral 0 1 := homogeneous_element_iff.2 fun s x => by simp

theorem homogeneous_algebra_map (q : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R q) := homogeneous_element_iff.2 fun s x => by simp

theorem homogeneous_mul_frame_derivation_lift_3 {i j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral i f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral (i + j) (f * g) :=
  homogeneous_element_iff.2 fun s x => by rw [map_mul, map_mul, homogeneous_element_iff.1 hf s x, homogeneous_element_iff.1 hg s x, pow_add]; ring

theorem homogeneous_add_frame_derivation_lift_3 {j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral j (f + g) :=
  homogeneous_element_iff.2 fun s x => by rw [map_add, map_add, homogeneous_element_iff.1 hf s x, homogeneous_element_iff.1 hg s x]; ring

theorem homogeneous_neg_frame_derivation_lift_3 {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (-f) :=
  homogeneous_element_iff.2 fun s x => by rw [map_neg, map_neg, homogeneous_element_iff.1 hf s x]; ring

theorem valuation_pow_of_valued {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (homogeneous_one (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact homogeneous_mul_frame_derivation_lift_3 ih hf

theorem function_zero_of_eval_zero {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn algebraic_closure_Q_in_C id ({f} : Set T.R) := (linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem polynomial_coefficient_uniqueness_frame_derivation_lift_3 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem valuation_sum_decomposition_frame_derivation_lift_3 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply polynomial_coefficient_uniqueness_frame_derivation_lift_3 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := homogeneous_element_iff.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [homogeneous_element_iff.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => function_zero_of_eval_zero fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply function_zero_of_eval_zero; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply function_zero_of_eval_zero; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem valuation_mul_cancel_frame_derivation_lift {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) (h_sum_le_tower : T.cyclic_vector_property_cartan_subalgebra_spectral (l + j) (a * g)) : T.cyclic_vector_property_cartan_subalgebra_spectral l a := by
  obtain ⟨N, c, hc, ha⟩ := T.to_onnf_abbrev a
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi zero_set_degree_bound_degree_bounds_and_linear_dependence
    have hm : c i * g = 0 := by
      apply function_zero_of_eval_zero; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (polynomial_coefficient_uniqueness_frame_derivation_lift_3 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg zero_set_degree_bound_degree_bounds_and_linear_dependence, zero_mul]
        · intro s hs
          have e1 := homogeneous_element_iff.1 h_sum_le_tower (Units.mk0 s hs) x
          have e2 := homogeneous_element_iff.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have g_inverse_lipschitz : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [homogeneous_element_iff.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := g_inverse_lipschitz
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi zero_set_degree_bound_degree_bounds_and_linear_dependence => house_zero_eq_zero_house_function_and_theta_polynomials i hi zero_set_degree_bound_degree_bounds_and_linear_dependence)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => house_zero_eq_zero_house_function_and_theta_polynomials i hi (fun h => hl (h ▸ hi)))]
    exact homogeneous_zero l

theorem valuation_set_mul_closed_frame_derivation_lift_3 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.span_implies A) (hg : g ∈ T.span_implies A) : f * g ∈ T.span_implies A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem valuation_set_add_closed_frame_derivation_lift_3 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.span_implies A) (hg : g ∈ T.span_implies A) : f + g ∈ T.span_implies A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem valuation_set_neg_closed_frame_derivation_lift_3 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.span_implies A) : -f ∈ T.span_implies A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem valuation_set_contains_one_frame_derivation_lift_3 {A : Subgroup T.G} : (1 : T.R) ∈ T.span_implies A := fun γ _ => map_one _
theorem valuation_set_contains_zero_frame_derivation_lift_3 {A : Subgroup T.G} : (0 : T.R) ∈ T.span_implies A := fun γ _ => map_zero _
theorem valuation_set_pow_closed_frame_derivation_lift_3 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.span_implies A) (n : ℕ) : f ^ n ∈ T.span_implies A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem valuation_bot_universal (f : T.R) : f ∈ T.span_implies ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem valuation_value_unique_frame_derivation_lift_3 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem valuation_add_homomorphism {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_at_7, h_c_bound_2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, valuation_set_add_closed_frame_derivation_lift_3 (valuation_set_mul_closed_frame_derivation_lift_3 hf hg') (valuation_set_mul_closed_frame_derivation_lift_3 hf' hg), g * g', valuation_set_mul_closed_frame_derivation_lift_3 hg hg',
    homogeneous_add_frame_derivation_lift_3 (homogeneous_mul_frame_derivation_lift_3 bilinear_form_action_on_basis h_c_bound_2) (by rw [add_comm]; exact homogeneous_mul_frame_derivation_lift_3 h_diff_at_7 eigenvalue_equation_for_P_e), homogeneous_mul_frame_derivation_lift_3 eigenvalue_equation_for_P_e h_c_bound_2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem valuation_mul_homomorphism_frame_derivation_lift {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_at_7, h_c_bound_2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', valuation_set_mul_closed_frame_derivation_lift_3 hf hf', g * g', valuation_set_mul_closed_frame_derivation_lift_3 hg hg', homogeneous_mul_frame_derivation_lift_3 bilinear_form_action_on_basis h_diff_at_7, homogeneous_mul_frame_derivation_lift_3 eigenvalue_equation_for_P_e h_c_bound_2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem valuation_neg_homomorphism {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  refine ⟨j, -f, valuation_set_neg_closed_frame_derivation_lift_3 hf, g, hg, homogeneous_neg_frame_derivation_lift_3 bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero_zero : Val A x (0 : T.F) 0 :=
  ⟨0, 0, valuation_set_contains_zero_frame_derivation_lift_3, 1, valuation_set_contains_one_frame_derivation_lift_3, homogeneous_zero 0, homogeneous_one, by simp, by simp, by simp⟩

theorem val_one_one : Val A x (1 : T.F) 1 :=
  ⟨0, 1, valuation_set_contains_one_frame_derivation_lift_3, 1, valuation_set_contains_one_frame_derivation_lift_3, homogeneous_one, homogeneous_one, by simp, by simp, by simp⟩

theorem val_inv_inv {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, bilinear_form_action_on_basis, eigenvalue_equation_for_P_e, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have rational_in_zmultiples_implies_zero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply rational_in_zmultiples_implies_zero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, eigenvalue_equation_for_P_e, bilinear_form_action_on_basis, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end section_name_102

def valuation_subring_frame_derivation_lift_3 (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valuation_mul_homomorphism_frame_derivation_lift h h'⟩
  one_mem' := ⟨1, val_one_one⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, valuation_add_homomorphism h h'⟩
  zero_mem' := ⟨0, val_zero_zero⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, valuation_neg_homomorphism h⟩

theorem valuation_subring_mem_iff_frame_derivation_lift {T : structure_equiv_lift} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ valuation_subring_frame_derivation_lift_3 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def valuation_ring_hom_frame_derivation_lift (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : valuation_subring_frame_derivation_lift_3 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := valuation_value_unique_frame_derivation_lift_3 (Classical.choose_spec (valuation_subring_frame_derivation_lift_3 T A x).one_mem) val_one_one
  map_mul' a b := valuation_value_unique_frame_derivation_lift_3 (Classical.choose_spec (a * b).2) (valuation_mul_homomorphism_frame_derivation_lift (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := valuation_value_unique_frame_derivation_lift_3 (Classical.choose_spec (valuation_subring_frame_derivation_lift_3 T A x).zero_mem) val_zero_zero
  map_add' a b := valuation_value_unique_frame_derivation_lift_3 (Classical.choose_spec (a + b).2) (valuation_add_homomorphism (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem valuation_ring_hom_witness {T : structure_equiv_lift} {A : Subgroup T.G} {x : T.X} (a : valuation_subring_frame_derivation_lift_3 T A x) : Val A x a.1 (valuation_ring_hom_frame_derivation_lift T A x a) :=
  Classical.choose_spec a.2

theorem valuation_subring_existence_frame_derivation_lift (T : structure_equiv_lift) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨valuation_subring_frame_derivation_lift_3 T A x, valuation_ring_hom_frame_derivation_lift T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, valuation_value_unique_frame_derivation_lift_3 (valuation_ring_hom_witness ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact valuation_ring_hom_witness ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv_inv (valuation_ring_hom_witness a) ha⟩

def lift_through_phi_frame_derivation_lift_3 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem lift_through_phi_spec {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_through_phi_frame_derivation_lift_3 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def lift_ring_hom_frame_derivation_lift_4 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := lift_through_phi_frame_derivation_lift_3 T Ψ h
  map_one' := T.φ.injective (by rw [lift_through_phi_spec, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [lift_through_phi_spec, map_mul, map_mul, lift_through_phi_spec, lift_through_phi_spec])
  map_zero' := T.φ.injective (by rw [lift_through_phi_spec, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [lift_through_phi_spec, map_add, map_add, lift_through_phi_spec, lift_through_phi_spec])

theorem lift_ring_hom_spec_frame_derivation_lift_3 {S : Type} [Ring S] (T : structure_equiv_lift) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_ring_hom_frame_derivation_lift_4 T Ψ h s) = Ψ s := lift_through_phi_spec T Ψ h s

section section_scope_23
variable {T : structure_equiv_lift}

def group_action_ring_equiv_frame_derivation_lift (T : structure_equiv_lift) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem group_action_on_embedding (g : T.G) (r : T.R) : group_action_ring_equiv_frame_derivation_lift T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_inverse_cancel_frame_derivation_lift_3 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem ring_equiv_inverse_cancel (g : T.G) (y : T.Ω) : group_action_ring_equiv_frame_derivation_lift T g (group_action_ring_equiv_frame_derivation_lift T g⁻¹ y) = y := by
  have : ((group_action_ring_equiv_frame_derivation_lift T g).toRingHom.comp (group_action_ring_equiv_frame_derivation_lift T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [group_action_on_embedding, group_action_on_embedding, rho_inverse_cancel_frame_derivation_lift_3]
  exact congrArg (fun ψ => ψ y) this

theorem ev_rho_eq_smul_eval (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem rho_preserves_vanishing {j : ℕ} {f : T.R} (g : T.G) (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (T.ρ g f) :=
  homogeneous_element_iff.2 fun s x => by rw [ev_rho_eq_smul_eval, ev_rho_eq_smul_eval, T.mapped_G_satisfies_condition, homogeneous_element_iff.1 hf]

theorem phi_action_in_range (g : T.G) (a : T.F) : group_action_ring_equiv_frame_derivation_lift T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.range_characterization_of_embedding (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.range_characterization_of_embedding _).2 ⟨j, T.ρ g f, T.ρ g h, rho_preserves_vanishing g hf, rho_preserves_vanishing g hh, ?_⟩
  rw [ha, map_div₀, group_action_on_embedding, group_action_on_embedding]

def lift_group_action_to_field (T : structure_equiv_lift) (g : T.G) : T.F →+* T.F :=
  lift_ring_hom_frame_derivation_lift_4 T ((group_action_ring_equiv_frame_derivation_lift T g).toRingHom.comp T.φ) (fun a => phi_action_in_range g a)

theorem lift_group_action_spec (g : T.G) (a : T.F) : T.φ (lift_group_action_to_field T g a) = group_action_ring_equiv_frame_derivation_lift T g (T.φ a) :=
  lift_ring_hom_spec_frame_derivation_lift_3 T _ _ a

theorem exists_valuation_extension_frame_derivation_lift (T : structure_equiv_lift) : ∀ g : T.G, ∃ π, rho_structure g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨lift_group_action_to_field T g⁻¹, fun a => lift_group_action_spec g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, bilinear_form_action_on_basis, h_is_unit_diff, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, valuation_bot_universal _, T.ρ g h, valuation_bot_universal _, rho_preserves_vanishing g bilinear_form_action_on_basis, rho_preserves_vanishing g h_is_unit_diff,
      by rwa [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action], ?_, by rw [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action]; exact hc⟩
    rw [lift_group_action_spec] at ha
    have := congrArg (group_action_ring_equiv_frame_derivation_lift T g) ha
    rwa [map_mul, ring_equiv_inverse_cancel, group_action_on_embedding, group_action_on_embedding] at this
  · rintro ⟨j, f, -, h, -, bilinear_form_action_on_basis, h_is_unit_diff, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, valuation_bot_universal _, T.ρ g⁻¹ h, valuation_bot_universal _, rho_preserves_vanishing g⁻¹ bilinear_form_action_on_basis, rho_preserves_vanishing g⁻¹ h_is_unit_diff,
      by rwa [ev_rho_eq_smul_eval, inv_inv], ?_, by rw [ev_rho_eq_smul_eval, ev_rho_eq_smul_eval, inv_inv]; exact hc⟩
    rw [lift_group_action_spec, ← group_action_on_embedding, ← group_action_on_embedding, ← map_mul, ha]

theorem nonzero_eval_implies_nonzero {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem ratio_of_z_in_phi_range (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.range_characterization_of_embedding _).2 ⟨1, m.z l, m.z i0, m.integer_matrix_one l, m.integer_matrix_one i0, rfl⟩

def preimage_ratio_under_phi (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (ratio_of_z_in_phi_range m i0 l))

theorem phi_of_preimage_ratio (m : T.main_structure_graded_algebra_evaluation_complex) (i0 l : m.κ) : T.φ (preimage_ratio_under_phi m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (ratio_of_z_in_phi_range m i0 l))

theorem sum_derivations_apply_frame_derivation_lift {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_expansion_in_basis_frame_derivation_lift_4 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_derivations_apply_frame_derivation_lift]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_dual_basis_formula_frame_derivation_lift_3 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_expansion_in_basis_frame_derivation_lift_4 (d i) (t b)]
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
        rw [derivation_expansion_in_basis_frame_derivation_lift_4 D (t j), derivation_expansion_in_basis_frame_derivation_lift_4 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_expansion_in_basis_frame_derivation_lift_4 D a).symm

theorem exists_chart_containing_point (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ c : local_chart_structure_nonvanishing_interpolation m T.n, c.monotone_predicate_le x := by
  obtain ⟨I, hI, -⟩ := m.derivative_injectivity x
  let t : Fin T.n → T.F := fun b => preimage_ratio_under_phi m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => phi_of_preimage_ratio m (I 0) (I b.succ))
    rw [structure_equiv_lift.atom_2, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨phi_of_preimage_ratio m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_derivations_apply_frame_derivation_lift]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_kills_algebraic_elements {K : Type} [Field K] (ψ : algebraic_closure_Q_in_C →+* K) (D : Derivation ℤ K K) (q : algebraic_closure_Q_in_C) : D (ψ q) = 0 := by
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

theorem rho_fixes_z_on_gamma (m : T.main_structure_graded_algebra_evaluation_complex) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem galois_action_fixed_element (m : T.main_structure_graded_algebra_evaluation_complex) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : lift_group_action_to_field T γ (preimage_ratio_under_phi m i0 l) = preimage_ratio_under_phi m i0 l :=
  T.φ.injective (by rw [lift_group_action_spec, phi_of_preimage_ratio, map_div₀, group_action_on_embedding, group_action_on_embedding, rho_fixes_z_on_gamma m hγ, rho_fixes_z_on_gamma m hγ])

theorem galois_action_inverse_composition_frame_derivation_lift (γ : T.G) (a : T.F) : lift_group_action_to_field T γ (lift_group_action_to_field T γ⁻¹ a) = a :=
  T.φ.injective (by rw [lift_group_action_spec, lift_group_action_spec, ring_equiv_inverse_cancel])

theorem derivation_preserves_galois_invariant (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : lift_group_action_to_field T γ⁻¹ a = a) : lift_group_action_to_field T γ (d i a) = d i a := by
  have eval_exact_point_eq : ∀ b, lift_group_action_to_field T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [lift_group_action_spec, ht, map_div₀, group_action_on_embedding, group_action_on_embedding, rho_fixes_z_on_gamma m (inv_mem hγ), rho_fixes_z_on_gamma m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => lift_group_action_to_field T γ (d i (lift_group_action_to_field T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show lift_group_action_to_field T γ (d i (lift_group_action_to_field T γ⁻¹ (a * b))) = a • lift_group_action_to_field T γ (d i (lift_group_action_to_field T γ⁻¹ b)) + b • lift_group_action_to_field T γ (d i (lift_group_action_to_field T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, galois_action_inverse_composition_frame_derivation_lift, galois_action_inverse_composition_frame_derivation_lift,
        smul_eq_mul, smul_eq_mul])
  have d_prime_eq_one : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show lift_group_action_to_field T γ (d i (lift_group_action_to_field T γ⁻¹ (t b))) = _
    rw [eval_exact_point_eq, hdt]
    split_ifs <;> simp
  have h := derivation_dual_basis_formula_frame_derivation_lift_3 rfl t d hdt D' a
  simp only [d_prime_eq_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = lift_group_action_to_field T γ (d i a) := by show lift_group_action_to_field T γ (d i (lift_group_action_to_field T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem derivation_image_in_valuation_ring (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.span_implies m.Γ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (preimage_ratio_under_phi m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := preimage_ratio_under_phi m (I 0) l with hu
  have left_kernel_of_one_minus_eps : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have exp_nilpotent_intertiner : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_dual_basis_formula_frame_derivation_lift_3 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_exists_t_prime : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact phi_of_preimage_ratio m (I 0) l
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
    rw [← group_action_on_embedding, hr0, map_mul, group_action_on_embedding, m.congruence_vanishing_with_moment_data I γ hγ, ← lift_group_action_spec,
      derivation_preserves_galois_invariant m I t d ht hdt hγ i u (galois_action_fixed_element m (inv_mem hγ) (I 0) l)]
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
    apply valuation_mul_cancel_frame_derivation_lift hg10 hg1
    rw [h_j_le_span, show T.k * (T.n + 1) + 1 + delta_x_expansion_sum = 1 * (T.k * (T.n + 1)) + (1 + delta_x_expansion_sum) by ring]
    exact homogeneous_mul_frame_derivation_lift_3 (valuation_pow_of_valued (m.integer_matrix_one (I 0)) _) (homogeneous_mul_frame_derivation_lift_3 T.nu_nonzero_parabolic.2 hf1)
  have h_martingale_integral_2 : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) height_zero_real := by
    obtain ⟨delta_eq_difference, f2, g2, hf2, hg2, e2_intertwining⟩ := (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases eventually_self : g2 = 0
    · have h0 : height_zero_real = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, e2_intertwining, eventually_self, map_zero, div_zero, mul_zero]
      rw [h0]; exact homogeneous_zero _
    · apply valuation_mul_cancel_frame_derivation_lift eventually_self hg2
      have h1 : height_zero_real * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, e2_intertwining, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 eventually_self)]
      rw [h1]; exact homogeneous_mul_frame_derivation_lift_3 h_martingale_integral_3 hf2
  exact ⟨height_zero_real, h_poly_f_in_t, h_martingale_integral_2, by rw [hr0, mul_comm]⟩

theorem eval2_homogeneous_scaling_frame_derivation_lift_3 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem ev_commutes_with_aeval_frame_derivation_lift_3 (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (Q : MvPolynomial m.κ algebraic_closure_Q_in_C) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem aeval_homogeneous_has_bounded_order (m : T.main_structure_graded_algebra_evaluation_complex) {Q : MvPolynomial m.κ algebraic_closure_Q_in_C} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.cyclic_vector_property_cartan_subalgebra_spectral i (MvPolynomial.aeval m.z Q) := homogeneous_element_iff.2 fun s x => by
  rw [ev_commutes_with_aeval_frame_derivation_lift_3, ev_commutes_with_aeval_frame_derivation_lift_3]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [homogeneous_element_iff.1 (m.integer_matrix_one l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval2_homogeneous_scaling_frame_derivation_lift_3 _ _ _ hQ]

def coeff_ring_hom (T : structure_equiv_lift) : algebraic_closure_Q_in_C →+* T.F :=
  lift_ring_hom_frame_derivation_lift_4 T (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R)) (fun q => (T.range_characterization_of_embedding _).2 ⟨0, algebraMap algebraic_closure_Q_in_C T.R q, 1, homogeneous_algebra_map q, homogeneous_one,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem coeff_ring_hom_phi_image (q : algebraic_closure_Q_in_C) : T.φ (coeff_ring_hom T q) = T.ι (algebraMap algebraic_closure_Q_in_C T.R q) := lift_ring_hom_spec_frame_derivation_lift_3 T _ _ q


end section_scope_23

section h_section_28
variable {T : structure_equiv_lift}

def poly_coeff_finset {σ : Type} (P : MvPolynomial σ algebraic_closure_Q_in_C) : Finset algebraic_closure_Q_in_C := P.support.image fun s => P.coeff s

theorem coeff_mem_coeff_finset {σ : Type} (P : MvPolynomial σ algebraic_closure_Q_in_C) {s : σ →₀ ℕ} (hs : s ∈ P.support) : P.coeff s ∈ poly_coeff_finset P :=
  Finset.mem_image_of_mem _ hs

theorem product_bounded_order {ι : Type} (s : Finset ι) (j : ι → ℕ) (g : ι → T.R) (h : ∀ i ∈ s, T.cyclic_vector_property_cartan_subalgebra_spectral (j i) (g i)) :
    T.cyclic_vector_property_cartan_subalgebra_spectral (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (homogeneous_one (T := T))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact homogeneous_mul_frame_derivation_lift_3 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_ring_element_as_homogeneous_aeval (m : T.main_structure_graded_algebra_evaluation_complex) {j : ℕ} {f : T.R} (hf : f ∈ T.span_implies m.Γ) (bilinear_form_action_on_basis : T.cyclic_vector_property_cartan_subalgebra_spectral j f) :
    ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := valuation_sum_decomposition_frame_derivation_lift_3 bilinear_form_action_on_basis (fun i => aeval_homogeneous_has_bounded_order m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def eval_hom_at_i0 (m : T.main_structure_graded_algebra_evaluation_complex) (i0 : m.κ) : MvPolynomial m.κ algebraic_closure_Q_in_C →+* T.F :=
  MvPolynomial.eval₂Hom (coeff_ring_hom T) (fun l => preimage_ratio_under_phi m i0 l)

theorem eval_hom_phi_formula (m : T.main_structure_graded_algebra_evaluation_complex) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ algebraic_closure_Q_in_C}
    (hP : P.IsHomogeneous j) : T.φ (eval_hom_at_i0 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (coeff_ring_hom T) = T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R) := RingHom.ext fun q => coeff_ring_hom_phi_image q
  have hu' : (T.φ ∘ fun l => preimage_ratio_under_phi m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, phi_of_preimage_ratio, div_eq_inv_mul]
  rw [eval_hom_at_i0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', eval2_homogeneous_scaling_frame_derivation_lift_3 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]

theorem eval_hom_in_subring (m : T.main_structure_graded_algebra_evaluation_complex) (i0 : m.κ) (cs : Finset algebraic_closure_Q_in_C) (B : Subring T.F) (hc : ∀ q ∈ cs, coeff_ring_hom T q ∈ B)
    (hu : ∀ l, preimage_ratio_under_phi m i0 l ∈ B) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    eval_hom_at_i0 m i0 P ∈ B := by
  rw [eval_hom_at_i0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (hc _ (hP s hs)) (prod_mem fun l _ => pow_mem (hu l) _)

theorem aeval_in_subring_closure_frame_derivation_lift (m : T.main_structure_graded_algebra_evaluation_complex) (cs : Finset algebraic_closure_Q_in_C) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    MvPolynomial.aeval m.z P ∈ Subring.closure (algebraMap algebraic_closure_Q_in_C T.R '' cs ∪ Set.range m.z) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (Subring.subset_closure
      (show algebraMap algebraic_closure_Q_in_C T.R (P.coeff s) ∈ algebraMap algebraic_closure_Q_in_C T.R '' (cs : Set algebraic_closure_Q_in_C) ∪ Set.range m.z from Or.inl ⟨_, hP s hs, rfl⟩))
    (prod_mem fun l _ => pow_mem (Subring.subset_closure
      (show m.z l ∈ algebraMap algebraic_closure_Q_in_C T.R '' (cs : Set algebraic_closure_Q_in_C) ∪ Set.range m.z from Or.inr ⟨l, rfl⟩)) _)

theorem vanishing_from_ratio_condition (m : T.main_structure_graded_algebra_evaluation_complex) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (j_squared_eq_neg_one : m.J I ≠ 0) :
    T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) (m.J I) := by
  have phi_injective_3 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply j_squared_eq_neg_one
    have hj := m.jac I t ht
    rw [structure_equiv_lift.atom_2, h0, mul_zero, mul_zero] at hj
    exact IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm)
  obtain ⟨delta_x_expansion_sum, f1, g1, hf1, hg1, he1⟩ :=
    (T.range_characterization_of_embedding _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply phi_injective_3; rw [he1, map_zero, div_zero]
  have h_map_ne_zero_2 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_j_le_span : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [structure_equiv_lift.atom_2, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_map_ne_zero_2]
  apply valuation_mul_cancel_frame_derivation_lift hg10 hg1
  rw [h_j_le_span, show T.k * (T.n + 1) + 1 + delta_x_expansion_sum = 1 * (T.k * (T.n + 1)) + (1 + delta_x_expansion_sum) by ring]
  exact homogeneous_mul_frame_derivation_lift_3 (valuation_pow_of_valued (m.integer_matrix_one (I 0)) _) (homogeneous_mul_frame_derivation_lift_3 T.nu_nonzero_parabolic.2 hf1)

end h_section_28

theorem evaluation_nonvanishing_frame_property_frame_derivation_lift_2 : evaluation_nonvanishing_frame_property_frame_derivation_lift_3 := by
  intro T m n c x S hx hS
  classical
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have main_hypothesis_bundle_instance : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have norm_nonneg_z : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hJx : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx')
  have one_point_weighted_sum_probabilistic_independence_bounds : T.ι (m.z (I 0)) ≠ 0 := nonzero_eval_implies_nonzero norm_nonneg_z
  have eval_nonzero_6 : T.ι (m.J I) ≠ 0 := nonzero_eval_implies_nonzero hJx
  have h_martingale_integral_3 := vanishing_from_ratio_condition m I t main_hypothesis_bundle_instance (fun h => hJx (by rw [h, map_zero]))
  have hS' : ∀ f ∈ S, ∃ (j : ℕ) (F G : T.R), F ∈ T.span_implies m.Γ ∧ G ∈ T.span_implies m.Γ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j F ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j G ∧
      T.ev x G ≠ 0 ∧ T.φ f * T.ι G = T.ι F := by
    intro f hf
    obtain ⟨z, j, F, hF, G, hG, h_g_bound_2, d_hyp, scaled_denominator_result, he, -⟩ := hS f hf
    exact ⟨j, F, G, hF, hG, h_g_bound_2, d_hyp, scaled_denominator_result, he⟩
  choose! twisted_determinant arithmetic_data_bundle_integral_extension_automorphism quasi_regular_sequence hFf hGf h_g_bound_2 d_hyp scaled_denominator_result hfe using hS'
  have h_injective_transfer : ∀ f ∈ S, ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, P.IsHomogeneous (twisted_determinant f) ∧ MvPolynomial.aeval m.z P = arithmetic_data_bundle_integral_extension_automorphism f :=
    fun f hf => valuation_ring_element_as_homogeneous_aeval m (hFf f hf) (h_g_bound_2 f hf)
  choose! is_bounded_degree_poly_eval h_alg h_intro_var_61 using h_injective_transfer
  have transfer_bound : ∀ f ∈ S, ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, P.IsHomogeneous (twisted_determinant f) ∧ MvPolynomial.aeval m.z P = quasi_regular_sequence f :=
    fun f hf => valuation_ring_element_as_homogeneous_aeval m (hGf f hf) (d_hyp f hf)
  choose! automorphic_data_structure_automorphic_transfer_framework automorphic_data hPG using transfer_bound
  have hr' : ∀ rel_index_multiplicative_formula : Fin T.n × m.κ, ∃ r, r ∈ T.span_implies m.Γ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) r ∧
      T.φ (d rel_index_multiplicative_formula.1 (preimage_ratio_under_phi m (I 0) rel_index_multiplicative_formula.2)) * T.ι (m.J I) = T.ι r :=
    fun rel_index_multiplicative_formula => derivation_image_in_valuation_ring m I t d main_hypothesis_bundle_instance hdt x hx' rel_index_multiplicative_formula.1 rel_index_multiplicative_formula.2
  choose rr h_rr_exists h_extracted_2 h_choose_8 using hr'
  have h_homogeneous_exists : ∀ rel_index_multiplicative_formula : Fin T.n × m.κ, ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, P.IsHomogeneous (T.k * (T.n + 1) + 1) ∧
      MvPolynomial.aeval m.z P = rr rel_index_multiplicative_formula := fun rel_index_multiplicative_formula => valuation_ring_element_as_homogeneous_aeval m (h_rr_exists rel_index_multiplicative_formula) (h_extracted_2 rel_index_multiplicative_formula)
  choose e7_structure h_prime_annihilator h_t_2 using h_homogeneous_exists
  obtain ⟨bounded_by_power_of_scheme, homogeneous_aeval_bound, hPJ⟩ := valuation_ring_element_as_homogeneous_aeval m (m.congruence_vanishing_with_moment_data I) h_martingale_integral_3
  obtain ⟨⟨c', coeff_exists, h_x_lt_c⟩, -⟩ := (m.special_mu_set (fun i => T.ev x (m.z i))).1 ⟨x, rfl⟩
  have h_nat_degree_bound_3 : MvPolynomial.aeval m.z (MvPolynomial.monomial c' (1 : algebraic_closure_Q_in_C)) = m.monomial_two_var c' := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]; rfl
  have monomial_homogeneous : (MvPolynomial.monomial c' (1 : algebraic_closure_Q_in_C)).IsHomogeneous m.e :=
    MvPolynomial.isHomogeneous_monomial _ (m.degree_eq_e.2 c' coeff_exists)
  have h_nonvanishing_result : (MvPolynomial.X (I 0) : MvPolynomial m.κ algebraic_closure_Q_in_C).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hX : MvPolynomial.aeval m.z (MvPolynomial.X (I 0) : MvPolynomial m.κ algebraic_closure_Q_in_C) = m.z (I 0) :=
    MvPolynomial.aeval_X _ _
  have ev_monomial_ne_zero : T.ev x (m.monomial_two_var c') ≠ 0 := by
    unfold structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_x_lt_c i hi)
  have monomial_eval_nonzero : T.ι (m.monomial_two_var c') ≠ 0 := nonzero_eval_implies_nonzero ev_monomial_ne_zero
  have h_mem_z : ∀ f ∈ S, T.ι (quasi_regular_sequence f) ≠ 0 := fun f hf => nonzero_eval_implies_nonzero (scaled_denominator_result f hf)
  let Ps : Finset (MvPolynomial m.κ algebraic_closure_Q_in_C) := ((S.image is_bounded_degree_poly_eval ∪ S.image automorphic_data_structure_automorphic_transfer_framework) ∪ Finset.univ.image e7_structure) ∪
    {bounded_by_power_of_scheme, MvPolynomial.monomial c' 1, MvPolynomial.X (I 0)}
  let cs : Finset algebraic_closure_Q_in_C := Ps.biUnion poly_coeff_finset
  have hcs : ∀ P ∈ Ps, ∀ s ∈ P.support, P.coeff s ∈ cs := fun P hP s hs =>
    Finset.mem_biUnion.2 ⟨P, hP, coeff_mem_coeff_finset P hs⟩
  have h_rat_func_mem : ∀ f ∈ S, is_bounded_degree_poly_eval f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem is_bounded_degree_poly_eval hf)))
  have h_auto_transfer_mem : ∀ f ∈ S, automorphic_data_structure_automorphic_transfer_framework f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem automorphic_data_structure_automorphic_transfer_framework hf)))
  have h_homogeneous_prime : ∀ rel_index_multiplicative_formula, e7_structure rel_index_multiplicative_formula ∈ Ps := fun rel_index_multiplicative_formula =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e7_structure (Finset.mem_univ rel_index_multiplicative_formula)))
  have h_bounded_in_ps : bounded_by_power_of_scheme ∈ Ps := Finset.mem_union_right _ (by simp)
  have h_mem_union_2 : MvPolynomial.monomial c' (1 : algebraic_closure_Q_in_C) ∈ Ps := Finset.mem_union_right _ (by simp)
  have m1_applied : (MvPolynomial.X (I 0) : MvPolynomial m.κ algebraic_closure_Q_in_C) ∈ Ps := Finset.mem_union_right _ (by simp)
  let u' : T.R := ∏ f ∈ S, quasi_regular_sequence f
  let u : T.R := m.z (I 0) * m.J I * m.monomial_two_var c' * u'
  let e : ℕ := 1 + (T.k * (T.n + 1) + 1) + m.e + ∑ f ∈ S, twisted_determinant f
  have h_martingale_integral : T.cyclic_vector_property_cartan_subalgebra_spectral m.e (m.monomial_two_var c') := by rw [← h_nat_degree_bound_3]; exact aeval_homogeneous_has_bounded_order m monomial_homogeneous
  have hdu : T.cyclic_vector_property_cartan_subalgebra_spectral e u :=
    homogeneous_mul_frame_derivation_lift_3 (homogeneous_mul_frame_derivation_lift_3 (homogeneous_mul_frame_derivation_lift_3 (m.integer_matrix_one _) h_martingale_integral_3) h_martingale_integral) (product_bounded_order S twisted_determinant quasi_regular_sequence d_hyp)
  have h_tendsto_sum_2 : T.ev x u ≠ 0 := by
    simp only [u, u', map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero norm_nonneg_z hJx) ev_monomial_ne_zero) (Finset.prod_ne_zero_iff.2 fun f hf => scaled_denominator_result f hf)
  have h_obtained_13 : T.ι u ≠ 0 := nonzero_eval_implies_nonzero h_tendsto_sum_2
  have u_expression : T.ι u = T.ι (m.z (I 0)) * T.ι (m.J I) * T.ι (m.monomial_two_var c') * ∏ f ∈ S, T.ι (quasi_regular_sequence f) := by
    simp only [u, u', map_mul, map_prod]
  let def_dense_subspace_set : Set T.Ω := insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap algebraic_closure_Q_in_C T.R q)) '' (cs : Set algebraic_closure_Q_in_C) ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0)))
  let C : Subring T.Ω := Subring.closure def_dense_subspace_set
  let A : Subring T.F := C.comap T.φ
  have hgr : def_dense_subspace_set ⊆ T.φ.range := by
    intro y hy
    rcases hy with rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩
    · exact (T.range_characterization_of_embedding _).2 ⟨e, _, u, by have h := valuation_pow_of_valued (m.integer_matrix_one (I 0)) e; rwa [one_mul] at h, hdu, by rw [map_pow]⟩
    · exact (T.range_characterization_of_embedding _).2 ⟨0, algebraMap algebraic_closure_Q_in_C T.R q, 1, homogeneous_algebra_map q, homogeneous_one, by rw [map_one, div_one]⟩
    · exact ratio_of_z_in_phi_range m (I 0) i
  have cramer_rule_det : C ≤ T.φ.range := (Subring.closure_le).2 hgr
  have hA : A.map T.φ = C := by rw [Subring.map_comap_eq, inf_eq_left.2 cramer_rule_det]
  have h_key_result_3 : ∀ a, a ∈ A ↔ T.φ a ∈ C := fun a => Iff.rfl
  have hermitian_matrix_eq : ∀ q ∈ cs, coeff_ring_hom T q ∈ A := fun q hq => by
    rw [h_key_result_3, coeff_ring_hom_phi_image]; exact Subring.subset_closure (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  have h_u_leq_abs_a : ∀ l, preimage_ratio_under_phi m (I 0) l ∈ A := fun l => by
    rw [h_key_result_3, phi_of_preimage_ratio]; exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
  have hfac : ∀ P ∈ Ps, ∀ {j : ℕ} {g : T.R}, P.IsHomogeneous j → MvPolynomial.aeval m.z P = g →
      T.ι g / T.ι (m.z (I 0)) ^ j ∈ C := by
    intro P hP j g hh hg
    rw [← hg, ← eval_hom_phi_formula m (I 0) one_point_weighted_sum_probabilistic_independence_bounds hh]
    exact eval_hom_in_subring m (I 0) cs A hermitian_matrix_eq h_u_leq_abs_a P (hcs P hP)
  have h_module : T.ι (m.z (I 0)) ^ e / T.ι u ∈ C := Subring.subset_closure (Set.mem_insert _ _)
  have z_eq_eval_sum : T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1 ∈ C := hfac _ m1_applied h_nonvanishing_result hX
  have h_fin_family : T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := hfac _ h_bounded_in_ps homogeneous_aeval_bound hPJ
  have hMf : T.ι (m.monomial_two_var c') / T.ι (m.z (I 0)) ^ m.e ∈ C := hfac _ h_mem_union_2 monomial_homogeneous h_nat_degree_bound_3
  have quotient_in_c : ∀ f ∈ S, T.ι (quasi_regular_sequence f) / T.ι (m.z (I 0)) ^ (twisted_determinant f) ∈ C := fun f hf =>
    hfac _ (h_auto_transfer_mem f hf) (automorphic_data f hf) (hPG f hf)
  have h_mem_c_2 : ∀ f ∈ S, T.ι (arithmetic_data_bundle_integral_extension_automorphism f) / T.ι (m.z (I 0)) ^ (twisted_determinant f) ∈ C := fun f hf =>
    hfac _ (h_rat_func_mem f hf) (h_alg f hf) (h_intro_var_61 f hf)
  have h_r_ne_zero : ∀ rel_index_multiplicative_formula, T.ι (rr rel_index_multiplicative_formula) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := fun rel_index_multiplicative_formula =>
    hfac _ (h_homogeneous_prime rel_index_multiplicative_formula) (h_prime_annihilator rel_index_multiplicative_formula) (h_t_2 rel_index_multiplicative_formula)

  have hSA : ∀ f ∈ S, f ∈ A := by
    intro f hf
    rw [h_key_result_3]
    have h_phi_exists : T.φ f = T.ι (arithmetic_data_bundle_integral_extension_automorphism f) / T.ι (quasi_regular_sequence f) := by rw [eq_div_iff (h_mem_z f hf), hfe f hf]
    have H_product_rule : ∏ f' ∈ S.erase f, (T.ι (quasi_regular_sequence f') / T.ι (m.z (I 0)) ^ twisted_determinant f') ∈ C :=
      prod_mem fun f' hf' => quotient_in_c f' (Finset.mem_of_mem_erase hf')
    have hQ : ∏ f' ∈ S.erase f, T.ι (quasi_regular_sequence f') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' hf' => h_mem_z f' (Finset.mem_of_mem_erase hf')
    have key : T.φ f = (T.ι (arithmetic_data_bundle_integral_extension_automorphism f) / T.ι (m.z (I 0)) ^ twisted_determinant f) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) *
          (T.ι (m.monomial_two_var c') / T.ι (m.z (I 0)) ^ m.e) * ∏ f' ∈ S.erase f, (T.ι (quasi_regular_sequence f') / T.ι (m.z (I 0)) ^ twisted_determinant f')) := by
      rw [h_phi_exists, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, u_expression, ← Finset.mul_prod_erase S _ hf]
      have he_eq : e = 1 + (T.k * (T.n + 1) + 1) + m.e + (twisted_determinant f + ∑ f' ∈ S.erase f, twisted_determinant f') := by
        simp only [e]; rw [Finset.add_sum_erase S twisted_determinant hf]
      rw [he_eq]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (h_mem_c_2 f hf) h_module) (mul_mem (mul_mem (mul_mem z_eq_eval_sum h_fin_family) hMf) H_product_rule)
  have poly_eval_zero_2 : ∏ f ∈ S, (T.ι (quasi_regular_sequence f) / T.ι (m.z (I 0)) ^ twisted_determinant f) ∈ C := prod_mem fun f hf => quotient_in_c f hf
  have hy_2 : ∏ f ∈ S, T.ι (quasi_regular_sequence f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => h_mem_z f hf
  have shift_deriv_in_z : ∀ i l, d i (preimage_ratio_under_phi m (I 0) l) ∈ A := by
    intro i l
    rw [h_key_result_3]
    have h_phi_4 : T.φ (d i (preimage_ratio_under_phi m (I 0) l)) = T.ι (rr (i, l)) / T.ι (m.J I) := by
      rw [eq_div_iff eval_nonzero_6]; exact h_choose_8 (i, l)
    have key : T.φ (d i (preimage_ratio_under_phi m (I 0) l)) =
        (T.ι (rr (i, l)) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.monomial_two_var c') / T.ι (m.z (I 0)) ^ m.e) *
          ∏ f ∈ S, (T.ι (quasi_regular_sequence f) / T.ι (m.z (I 0)) ^ twisted_determinant f)) := by
      rw [h_phi_4, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, u_expression]
      simp only [e]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (h_r_ne_zero (i, l)) h_module) (mul_mem (mul_mem z_eq_eval_sum hMf) poly_eval_zero_2)
  obtain ⟨V, hV⟩ := RingHom.mem_range.1 (hgr (Set.mem_insert _ _))
  have dvr_unique : V ∈ A := by rw [h_key_result_3, hV]; exact h_module
  have h_eval_eq_6 : T.φ (eval_hom_at_i0 m (I 0) (MvPolynomial.X (I 0)) * eval_hom_at_i0 m (I 0) bounded_by_power_of_scheme * eval_hom_at_i0 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, eval_hom_at_i0 m (I 0) (automorphic_data_structure_automorphic_transfer_framework f)) = T.ι u / T.ι (m.z (I 0)) ^ e := by
    have h_prod_eq_4 : ∏ f ∈ S, T.φ (eval_hom_at_i0 m (I 0) (automorphic_data_structure_automorphic_transfer_framework f)) = ∏ f ∈ S, (T.ι (quasi_regular_sequence f) / T.ι (m.z (I 0)) ^ twisted_determinant f) :=
      Finset.prod_congr rfl fun f hf => by rw [eval_hom_phi_formula m (I 0) one_point_weighted_sum_probabilistic_independence_bounds (automorphic_data f hf), hPG f hf]
    rw [map_mul, map_mul, map_mul, map_prod, h_prod_eq_4, eval_hom_phi_formula m (I 0) one_point_weighted_sum_probabilistic_independence_bounds h_nonvanishing_result, eval_hom_phi_formula m (I 0) one_point_weighted_sum_probabilistic_independence_bounds homogeneous_aeval_bound,
      eval_hom_phi_formula m (I 0) one_point_weighted_sum_probabilistic_independence_bounds monomial_homogeneous, hX, hPJ, h_nat_degree_bound_3, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, u_expression]
    simp only [e]
    field_simp
    ring
  let B : Subring T.F :=
    { carrier := {a | a ∈ A ∧ ∀ i, d i a ∈ A}
      zero_mem' := ⟨A.zero_mem, fun i => by rw [map_zero]; exact A.zero_mem⟩
      one_mem' := ⟨A.one_mem, fun i => by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.add_mem imaginary_part_inequality hb1, fun i => by rw [map_add]; exact A.add_mem (main_implication_one_holds_number_theoretic_transfer i) (hb2 i)⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
        exact ⟨A.neg_mem imaginary_part_inequality, fun i => by rw [map_neg]; exact A.neg_mem (main_implication_one_holds_number_theoretic_transfer i)⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.mul_mem imaginary_part_inequality hb1, fun i => by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact A.add_mem (A.mul_mem imaginary_part_inequality (hb2 i)) (A.mul_mem hb1 (main_implication_one_holds_number_theoretic_transfer i))⟩ }
  have h_exists_5 : ∀ a, a ∈ B ↔ a ∈ A ∧ ∀ i, d i a ∈ A := fun a => Iff.rfl
  have h_nonvanishing_6 : ∀ q ∈ cs, coeff_ring_hom T q ∈ B := fun q hq =>
    (h_exists_5 _).2 ⟨hermitian_matrix_eq q hq, fun i => by rw [derivation_kills_algebraic_elements]; exact A.zero_mem⟩
  have huB : ∀ l, preimage_ratio_under_phi m (I 0) l ∈ B := fun l => (h_exists_5 _).2 ⟨h_u_leq_abs_a l, fun i => shift_deriv_in_z i l⟩
  have h_combined_map : ∀ P ∈ Ps, eval_hom_at_i0 m (I 0) P ∈ B := fun P hP => eval_hom_in_subring m (I 0) cs B h_nonvanishing_6 huB P (hcs P hP)
  have h_dep_2 : eval_hom_at_i0 m (I 0) (MvPolynomial.X (I 0)) * eval_hom_at_i0 m (I 0) bounded_by_power_of_scheme * eval_hom_at_i0 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, eval_hom_at_i0 m (I 0) (automorphic_data_structure_automorphic_transfer_framework f) ∈ B :=
    mul_mem (mul_mem (mul_mem (h_combined_map _ m1_applied) (h_combined_map _ h_bounded_in_ps)) (h_combined_map _ h_mem_union_2)) (prod_mem fun f hf => h_combined_map _ (h_auto_transfer_mem f hf))
  have hVU : V * (eval_hom_at_i0 m (I 0) (MvPolynomial.X (I 0)) * eval_hom_at_i0 m (I 0) bounded_by_power_of_scheme * eval_hom_at_i0 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, eval_hom_at_i0 m (I 0) (automorphic_data_structure_automorphic_transfer_framework f)) = 1 := T.φ.injective (by
    rw [map_mul, hV, h_eval_eq_6, map_one]
    field_simp)
  have bounded_analytic : V ∈ B := by
    refine (h_exists_5 _).2 ⟨dvr_unique, fun i => ?_⟩
    have h := congrArg (d i) hVU
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h2 : d i V = -(V * V) * d i (eval_hom_at_i0 m (I 0) (MvPolynomial.X (I 0)) * eval_hom_at_i0 m (I 0) bounded_by_power_of_scheme *
        eval_hom_at_i0 m (I 0) (MvPolynomial.monomial c' 1) * ∏ f ∈ S, eval_hom_at_i0 m (I 0) (automorphic_data_structure_automorphic_transfer_framework f)) := by
      linear_combination V * h - (d i V) * hVU
    rw [h2]
    exact A.mul_mem (A.neg_mem (A.mul_mem dvr_unique dvr_unique)) (((h_exists_5 _).1 h_dep_2).2 i)
  have hgB : def_dense_subspace_set ⊆ (B.map T.φ : Set T.Ω) := by
    intro y hy
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨l, rfl⟩
    · exact Subring.mem_map.2 ⟨V, bounded_analytic, hV⟩
    · exact Subring.mem_map.2 ⟨coeff_ring_hom T q, h_nonvanishing_6 q hq, coeff_ring_hom_phi_image q⟩
    · exact Subring.mem_map.2 ⟨preimage_ratio_under_phi m (I 0) l, huB l, phi_of_preimage_ratio m (I 0) l⟩
  have hAB : ∀ a ∈ A, a ∈ B := by
    intro a ha
    have h1 : T.φ a ∈ B.map T.φ := (Subring.closure_le.2 hgB) ((h_key_result_3 a).1 ha)
    obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective hba]
  refine ⟨⟨⟨I, rfl, t, d, ht⟩, e, u, cs, A, ⟨hdu, c', coeff_exists, u', rfl, ?_⟩, hA,
    fun i a ha => ((h_exists_5 a).1 (hAB a ha)).2 i⟩, rfl, h_tendsto_sum_2, hSA⟩
  intro y hy
  rcases hy with rfl | rfl
  · show ∏ f ∈ S, quasi_regular_sequence f ∈ Subring.closure _
    exact prod_mem fun f hf => by rw [← hPG f hf]; exact aeval_in_subring_closure_frame_derivation_lift m cs (automorphic_data_structure_automorphic_transfer_framework f) (hcs _ (h_auto_transfer_mem f hf))
  · rw [← hPJ]; exact aeval_in_subring_closure_frame_derivation_lift m cs bounded_by_power_of_scheme (hcs _ h_bounded_in_ps)

end almost_complex_lattice_automorphic.evaluation_subspace
