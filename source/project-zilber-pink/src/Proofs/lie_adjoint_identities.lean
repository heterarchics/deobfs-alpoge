import Mathlib
import Proofs.lie_adjugation_intertwining_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_matrix_entry_formula_lie_adjugation_intertwining (x : Fin n → ℂ) (a b : Fin n) : ad L ℂ x a b = ∑ i, x i * (L.c i a b : ℂ) := by
  simp [ad, Matrix.sum_apply]

theorem ad_additive_lie_adjugation_intertwining (x y : Fin n → ℂ) : ad L ℂ (x + y) = ad L ℂ x + ad L ℂ y := by
  ext a b
  simp only [ad_matrix_entry_formula_lie_adjugation_intertwining, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ad_smul_linear_lie_adjugation_intertwining (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  ext a b
  simp only [ad_matrix_entry_formula_lie_adjugation_intertwining, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem ad_apply_component (x y : Fin n → ℂ) (a : Fin n) :
    (ad L ℂ x *ᵥ y) a = ∑ i, ∑ b, x i * y b * (L.c i a b : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, ad_matrix_entry_formula_lie_adjugation_intertwining, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem ad_antisymmetric_lie_adjugation_intertwining (x y : Fin n → ℂ) : ad L ℂ x *ᵥ y = -(ad L ℂ y *ᵥ x) := by
  funext a
  rw [Pi.neg_apply, ad_apply_component, ad_apply_component]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [L.alt b i a]
  push_cast
  ring

theorem ad_commutator_identity (x y : Fin n → ℂ) :
    ad L ℂ (ad L ℂ x *ᵥ y) = ad L ℂ x * ad L ℂ y - ad L ℂ y * ad L ℂ x := by
  set C : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => (L.c i).map (Int.cast : ℤ → ℂ) with hC
  have ad_eq_sum : ∀ z : Fin n → ℂ, ad L ℂ z = ∑ i, z i • C i := fun z => rfl
  have jacobian_det_times_density_eq_one : ∀ i j, C i * C j - C j * C i = ∑ k, (L.c i k j : ℂ) • C k := by
    intro i j
    ext a b
    have := congrFun (congrFun (L.jac i j) a) b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [C, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply]
    exact_mod_cast this
  have e1 : ad L ℂ (ad L ℂ x *ᵥ y) = ∑ i, ∑ j, (x i * y j) • (C i * C j - C j * C i) := by
    rw [ad_eq_sum (ad L ℂ x *ᵥ y)]
    simp only [ad_apply_component, jacobian_det_times_density_eq_one, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 : ad L ℂ x * ad L ℂ y = ∑ i, ∑ j, (x i * y j) • (C i * C j) := by
    rw [ad_eq_sum x, ad_eq_sum y, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have g_inverse_lipschitz : ad L ℂ y * ad L ℂ x = ∑ i, ∑ j, (x i * y j) • (C j * C i) := by
    rw [ad_eq_sum x, ad_eq_sum y, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (y _)]
  rw [e1, e2, g_inverse_lipschitz, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub]

theorem ad_levi_civita_lie_adjugation_intertwining (s x y : Fin n → ℂ) :
    ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = ad L ℂ (ad L ℂ s *ᵥ x) *ᵥ y + ad L ℂ x *ᵥ (ad L ℂ s *ᵥ y) := by
  rw [ad_commutator_identity, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

def ad_to_end (x : Fin n → ℂ) : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' (ad L ℂ x)

theorem ad_to_end_apply (x v : Fin n → ℂ) : ad_to_end L x v = ad L ℂ x *ᵥ v := Matrix.toLinAlgEquiv'_apply _ _

theorem lie_bracket_ad_to_end (x v : Fin n → ℂ) : ⁅ad_to_end L x, v⁆ = ad L ℂ x *ᵥ v := ad_to_end_apply L x v

theorem lie_bracket_ad_to_end_pair (x y : Fin n → ℂ) : ⁅ad_to_end L x, ad_to_end L y⁆ = ad_to_end L (ad L ℂ x *ᵥ y) := by
  rw [Ring.lie_def, ad_to_end, ad_to_end, ad_to_end, ad_commutator_identity, map_sub, map_mul, map_mul]

theorem ad_to_end_smul (c : ℂ) (x : Fin n → ℂ) : ad_to_end L (c • x) = c • ad_to_end L x := by
  rw [ad_to_end, ad_to_end, ad_smul_linear_lie_adjugation_intertwining, map_smul]

end

theorem sl2_weight_vector_f_nonzero {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (boolean_component_weight : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (h_log_height_eq_2 : ⁅h, v⁆ = (μ : ℂ) • v) :
    ⁅f, v⁆ ≠ 0 := by
  intro H
  have P : t.symm.HasPrimitiveVectorWith v (-(μ : ℂ)) := ⟨boolean_component_weight, by rw [neg_lie, h_log_height_eq_2, neg_smul], H⟩
  obtain ⟨k, hk⟩ := P.exists_nat
  have h1 : ((k + μ : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hk
  have h2 : k + μ = 0 := by exact_mod_cast h1
  omega

theorem sl2_weight_vector_e_f_nonzero {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (boolean_component_weight : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (h_log_height_eq_2 : ⁅h, v⁆ = (μ : ℂ) • v)
    (exists_integer_valued_element_sharing_kernel : ∀ r : ℕ, ((LieModule.toEnd ℂ G M f) ^ r) (((LieModule.toEnd ℂ G M e) ^ r) v) ∈ ℂ ∙ v) :
    ⁅e, ⁅f, v⁆⁆ ≠ 0 := by
  set E := LieModule.toEnd ℂ G M e with hE
  set F := LieModule.toEnd ℂ G M f with hF
  have hw : ∀ k : ℕ, ⁅h, (E ^ k) v⁆ = ((μ : ℂ) + 2 * k) • (E ^ k) v := t.lie_h_pow_toEnd_e h_log_height_eq_2
  have hz : ∃ k, (E ^ k) v = 0 := by
    by_contra! contra
    let shifted_k (k : ℕ) : ℂ := (μ : ℂ) + 2 * (k : ℂ)
    have h_inj : Function.Injective shifted_k := fun a b hab => by
      simpa [shifted_k, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range shifted_k) :
        (LieModule.toEnd ℂ G M h).HasEigenvector ν ((E ^ ν.property.choose) v) := by
      set k := ν.property.choose
      refine ⟨?_, contra k⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, ← ν.property.choose_spec]
      exact hw k
    have _i := ((LieModule.toEnd ℂ G M h).eigenvectors_linearIndependent (Set.range shifted_k) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨r, h_r_ne_nil, h_succ_ne_zero⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using boolean_component_weight) hz
  have hex : ⁅e, (E ^ r) v⁆ = 0 := by
    rw [← LieModule.toEnd_apply_apply ℂ, ← hE, ← Module.End.mul_apply, ← pow_succ']
    exact h_succ_ne_zero
  have P : t.HasPrimitiveVectorWith ((E ^ r) v) ((μ : ℂ) + 2 * r) := ⟨h_r_ne_nil, hw r, hex⟩
  obtain ⟨N, hN⟩ := P.exists_nat
  have term_hjesdr : μ + 2 * r = N := by exact_mod_cast hN
  have hfr : (F ^ r) ((E ^ r) v) ≠ 0 := P.pow_toEnd_f_ne_zero_of_eq_nat hN (by omega)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (exists_integer_valued_element_sharing_kernel r)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hfr hc.symm
  have key := P.lie_e_pow_succ_toEnd_f r
  have hFs : (F ^ (r + 1)) ((E ^ r) v) = c • ⁅f, v⁆ := by
    rw [pow_succ', Module.End.mul_apply, ← hc, map_smul, hF, LieModule.toEnd_apply_apply]
  rw [hFs, lie_smul, ← hc, smul_smul] at key
  intro H
  rw [H, smul_zero] at key
  have hk : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) * c ≠ 0 := by
    have : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) = (((r + 1) * (μ + r) : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hc0
  exact hk (smul_eq_zero.mp key.symm |>.resolve_right boolean_component_weight)

section
variable {n : ℕ} {L : structure_alt_jac n} {T : Submodule ℂ (vec_2 n ℂ)} (R : weight_decomposition_proximity.weight_space_structure L T)

theorem ad_z_in_T (i : Fin R.m) : ad L ℂ (R.z i) *ᵥ R.z (R.star_pair_index i) ∈ T := (R.co i).1
theorem alpha_of_ad_z_eq_A (i j : Fin R.m) : R.α j (ad L ℂ (R.z i) *ᵥ R.z (R.star_pair_index i)) = (R.A i j : ℂ) := ((R.co i).2.2 j).1
theorem cartan_diagonal_eq_two (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1
theorem ad_s_on_z_eigenvector (i : Fin R.m) : ∀ s ∈ T, ad L ℂ s *ᵥ R.z i = R.α i s • R.z i := fun s hs => ((R.span_covers_top s hs).2 i).1
theorem alpha_negation (i : Fin R.m) : ∀ s ∈ T, R.α (R.star_pair_index i) s = - R.α i s := fun s hs => ((R.span_covers_top s hs).2 i).2
theorem involution_is_involutive_lie_adjugation_intertwining (i : Fin R.m) : R.star_pair_index (R.star_pair_index i) = i :=
  R.inj _ _ fun s hs => by rw [alpha_negation R _ s hs, alpha_negation R _ s hs, neg_neg]

theorem eigenvector_implies_root_space (l : vec_2 n ℂ → ℂ) (y : vec_2 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = l s • y)
    (s₀ : vec_2 n ℂ) (hs₀ : s₀ ∈ T) (hl : l s₀ ≠ 0) (hy0 : y ≠ 0) :
    ∃ k, (∀ s ∈ T, R.α k s = l s) ∧ y ∈ Submodule.span ℂ {R.z k} := by
  classical
  obtain ⟨ht, hπ⟩ := R.dec y
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hπ i)
  set t := y - ∑ i, R.π i *ᵥ y with t_def
  have second_component_2 : y = t + ∑ i, c i • R.z i := by simp only [hc, t_def, sub_add_cancel]
  have h_trace_comp : ∀ b i, R.π b *ᵥ R.z i = if i = b then R.z b else 0 := by
    intro b i
    split_ifs with h
    · subst h; exact (R.existence_of_commuting_projection i).2.1
    · exact (R.existence_of_commuting_projection i).2.2.1 b (Ne.symm h)
  have h_forall_b : ∀ b (t' : vec_2 n ℂ) (d : Fin R.m → ℂ), t' ∈ T →
      R.π b *ᵥ (t' + ∑ i, d i • R.z i) = d b • R.z b := by
    intro b t' d ht'
    rw [Matrix.mulVec_add, (R.existence_of_commuting_projection b).2.2.2 t' ht', zero_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, h_trace_comp, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_vol_bound : ∀ s ∈ T, ad L ℂ s *ᵥ y = ∑ i, (c i * R.α i s) • R.z i := by
    intro s hs
    rw [second_component_2, Matrix.mulVec_add, (R.span_covers_top s hs).1 t ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, ad_s_on_z_eigenvector R i s hs, smul_smul]
  have hcb : ∀ b, c b ≠ 0 → ∀ s ∈ T, R.α b s = l s := by
    intro b hb s hs
    have h1 : R.π b *ᵥ (ad L ℂ s *ᵥ y) = R.π b *ᵥ (l s • y) := by rw [hy s hs]
    rw [h_vol_bound s hs, ← zero_add (∑ i, (c i * R.α i s) • R.z i), h_forall_b b 0 _ T.zero_mem, second_component_2,
      Matrix.mulVec_smul, h_forall_b b t c ht, smul_smul] at h1
    have h2 : (c b * R.α b s - l s * c b) • R.z b = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : c b * (R.α b s - l s) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    · exact absurd h3 (R.existence_of_commuting_projection b).1
  have height_of_finite_family_nonneg : t = 0 := by
    have h1 := hy s₀ hs₀
    rw [h_vol_bound s₀ hs₀] at h1
    have h2 : ∑ i, (c i * R.α i s₀) • R.z i = l s₀ • ∑ i, c i • R.z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      by_cases hi : c i = 0
      · simp [hi]
      · rw [hcb i hi s₀ hs₀, mul_comm]
    have h4 : l s₀ • y = l s₀ • t + l s₀ • ∑ i, c i • R.z i := by rw [← smul_add, ← second_component_2]
    rw [h2, h4] at h1
    have h3 : l s₀ • t = 0 := add_eq_right.mp h1.symm
    exact (smul_eq_zero.mp h3).resolve_left hl
  have hy' : y = ∑ i, c i • R.z i := by rw [second_component_2, height_of_finite_family_nonneg, zero_add]
  have hex : ∃ k, c k ≠ 0 := by
    by_contra! h0
    exact hy0 (by rw [hy']; simp [h0])
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hcb k hk, ?_⟩
  have : y = c k • R.z k := by
    rw [hy', Finset.sum_eq_single k]
    · intro b _ h_dim_bound
      by_cases hb : c b = 0
      · simp [hb]
      · exact absurd (R.inj b k fun s hs => by rw [hcb b hb s hs, hcb k hk s hs]) h_dim_bound
    · simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem eigenvector_in_root_span (i : Fin R.m) (y : vec_2 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = R.α i s • y) :
    y ∈ Submodule.span ℂ {R.z i} := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have hl : R.α i (ad L ℂ (R.z i) *ᵥ R.z (R.star_pair_index i)) ≠ 0 := by
    rw [alpha_of_ad_z_eq_A, cartan_diagonal_eq_two]; norm_num
  obtain ⟨k, hk, hyk⟩ := eigenvector_implies_root_space R (R.α i) y hy _ (ad_z_in_T R i) hl hy0
  rwa [R.inj k i hk] at hyk

theorem bracket_of_eigenvectors_weight_addition (x y : vec_2 n ℂ) (a b : vec_2 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = a s • x)
    (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = b s • y) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = (a s + b s) • (ad L ℂ x *ᵥ y) := by
  intro s hs
  rw [ad_levi_civita_lie_adjugation_intertwining, hx s hs, hy s hs, ad_smul_linear_lie_adjugation_intertwining, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

end

section
variable {n : ℕ} (L : structure_alt_jac n)

def trace_form (x y : vec_2 n ℂ) : ℂ := Matrix.trace (ad L ℂ x * ad L ℂ y)

theorem trace_form_associativity (x y w : vec_2 n ℂ) : trace_form L (ad L ℂ x *ᵥ y) w = trace_form L x (ad L ℂ y *ᵥ w) := by
  unfold trace_form
  rw [ad_commutator_identity, ad_commutator_identity, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have : Matrix.trace (ad L ℂ y * ad L ℂ x * ad L ℂ w) = Matrix.trace (ad L ℂ x * (ad L ℂ w * ad L ℂ y)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc]

theorem trace_form_symmetric (x y : vec_2 n ℂ) : trace_form L x y = trace_form L y x := Matrix.trace_mul_comm _ _

theorem trace_form_linear_in_second_arg (x y : vec_2 n ℂ) (c : ℂ) : trace_form L x (c • y) = c * trace_form L x y := by
  unfold trace_form
  rw [ad_smul_linear_lie_adjugation_intertwining, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end

section
variable {n : ℕ} {L : structure_alt_jac n} {T : Submodule ℂ (vec_2 n ℂ)} (R : weight_decomposition_proximity.weight_space_structure L T)

theorem trace_form_root_vector_weight (j : Fin R.m) (s : vec_2 n ℂ) (hs : s ∈ T) :
    trace_form L (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j)) s = R.α j s * trace_form L (R.z j) (R.z (R.star_pair_index j)) := by
  rw [trace_form_associativity, ad_antisymmetric_lie_adjugation_intertwining L (R.z (R.star_pair_index j)) s, ad_s_on_z_eigenvector R _ s hs, alpha_negation R j s hs, neg_smul, neg_neg,
    trace_form_linear_in_second_arg]

theorem trace_form_bracket_squared_equals_sum_A_squared (j : Fin R.m) :
    trace_form L (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j)) (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
  set h := ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j) with hh
  have hT : h ∈ T := ad_z_in_T R j
  have h_deformation : ∀ a (w : vec_2 n ℂ), w ∈ Submodule.span ℂ {R.z a} → ad L ℂ h *ᵥ w = (R.A j a : ℂ) • w := by
    intro a w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, ad_s_on_z_eigenvector R a h hT, hh, alpha_of_ad_z_eq_A, smul_comm]
  have hH : ∀ y, ad L ℂ h *ᵥ y = ∑ a, (R.A j a : ℂ) • (R.π a *ᵥ y) := by
    intro y
    obtain ⟨ht, hπ⟩ := R.dec y
    have e : y = (y - ∑ a, R.π a *ᵥ y) + ∑ a, R.π a *ᵥ y := (sub_add_cancel _ _).symm
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add, (R.span_covers_top h hT).1 _ ht, zero_add, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => h_deformation a _ (hπ a)
  have h_height_def_2 : ad L ℂ h * ad L ℂ h = ∑ a, ((R.A j a : ℂ)) ^ 2 • R.π a := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, hH y, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, h_deformation a _ ((R.dec y).2 a), smul_smul, Matrix.smul_mulVec, sq]
  have pred_trace : ∀ a, Matrix.trace (R.π a) = 1 := by
    intro a
    have hP : LinearMap.IsProj (Submodule.span ℂ {R.z a}) (Matrix.toLin' (R.π a)) :=
      ⟨fun y => by rw [Matrix.toLin'_apply]; exact (R.dec y).2 a, fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [Matrix.toLin'_apply, Matrix.mulVec_smul, (R.existence_of_commuting_projection a).2.1]⟩
    have := hP.trace
    rw [finrank_span_singleton (R.existence_of_commuting_projection a).1, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
    exact_mod_cast this
  unfold trace_form
  rw [h_height_def_2, Matrix.trace_sum]
  simp only [Matrix.trace_smul, pred_trace, smul_eq_mul, mul_one]

theorem sum_A_squared_positive (j : Fin R.m) : 0 < ∑ a, (R.A j a) ^ 2 := by
  have h1 : (R.A j j) ^ 2 ≤ ∑ a, (R.A j a) ^ 2 :=
    Finset.single_le_sum (f := fun a => (R.A j a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  rw [cartan_diagonal_eq_two] at h1
  linarith

theorem cross_ratio_A_entries (i j : Fin R.m) : R.A j i * ∑ a, (R.A i a) ^ 2 = R.A i j * ∑ a, (R.A j a) ^ 2 := by
  have sc_inv_lam_pow_c : 2 * trace_form L (R.z i) (R.z (R.star_pair_index i)) = ∑ a, ((R.A i a : ℂ)) ^ 2 := by
    rw [← trace_form_bracket_squared_equals_sum_A_squared R i, trace_form_root_vector_weight R i _ (ad_z_in_T R i), alpha_of_ad_z_eq_A, cartan_diagonal_eq_two]; push_cast; ring
  have coordinate_growth_bound : 2 * trace_form L (R.z j) (R.z (R.star_pair_index j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
    rw [← trace_form_bracket_squared_equals_sum_A_squared R j, trace_form_root_vector_weight R j _ (ad_z_in_T R j), alpha_of_ad_z_eq_A, cartan_diagonal_eq_two]; push_cast; ring
  have matrix_right_inverse := trace_form_root_vector_weight R i _ (ad_z_in_T R j)
  have matrix_left_inverse := trace_form_root_vector_weight R j _ (ad_z_in_T R i)
  rw [alpha_of_ad_z_eq_A] at matrix_right_inverse matrix_left_inverse
  have global_lift_condition := trace_form_symmetric L (ad L ℂ (R.z i) *ᵥ R.z (R.star_pair_index i)) (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j))
  rw [matrix_right_inverse, matrix_left_inverse] at global_lift_condition
  have : ((R.A j i * ∑ a, (R.A i a) ^ 2 : ℤ) : ℂ) = ((R.A i j * ∑ a, (R.A j a) ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← sc_inv_lam_pow_c, ← coordinate_growth_bound]
    linear_combination 2 * global_lift_condition
  exact_mod_cast this

theorem A_entry_positivity_symmetry (i j : Fin R.m) (h : 0 < R.A i j) : 0 < R.A j i := by
  have e := cross_ratio_A_entries R i j
  have s1 := sum_A_squared_positive R i
  have s2 := sum_A_squared_positive R j
  by_contra hc
  push Not at hc
  nlinarith

theorem ad_power_eigenvalue_shift (x v : vec_2 n ℂ) (a b : vec_2 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = b s • x)
    (boolean_component_weight : ∀ s ∈ T, ad L ℂ s *ᵥ v = a s • v) (k : ℕ) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (ad_to_end L x)) ^ k) v)
      = (a s + k * b s) • (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (ad_to_end L x)) ^ k) v) := by
  induction k with
  | zero => intro s hs; simpa using boolean_component_weight s hs
  | succ k ih =>
    intro s hs
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, lie_bracket_ad_to_end,
      bracket_of_eigenvectors_weight_addition x _ b (fun s => a s + k * b s) hx ih s hs]
    congr 1
    push_cast
    ring

end

section
variable {n : ℕ} {L : structure_alt_jac n} {T : Submodule ℂ (vec_2 n ℂ)} (R : weight_decomposition_proximity.weight_space_structure L T)

theorem root_vectors_form_sl2_triple (j : Fin R.m) :
    IsSl2Triple (ad_to_end L (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j))) (ad_to_end L (R.z j)) (ad_to_end L (R.z (R.star_pair_index j))) where
  h_ne_zero := by
    intro h0
    have := congrArg (fun φ : Module.End ℂ (Fin n → ℂ) => φ (R.z j)) h0
    simp only [ad_to_end_apply, LinearMap.zero_apply] at this
    rw [ad_s_on_z_eigenvector R j _ (ad_z_in_T R j), alpha_of_ad_z_eq_A, cartan_diagonal_eq_two] at this
    exact (R.existence_of_commuting_projection j).1 ((smul_eq_zero.mp this).resolve_left (by norm_num))
  lie_e_f := lie_bracket_ad_to_end_pair L _ _
  lie_h_e_nsmul := by
    rw [lie_bracket_ad_to_end_pair, ad_s_on_z_eigenvector R j _ (ad_z_in_T R j), alpha_of_ad_z_eq_A, cartan_diagonal_eq_two, ad_to_end_smul]
    push_cast
    rw [two_smul ℂ, two_nsmul]
  lie_h_f_nsmul := by
    rw [lie_bracket_ad_to_end_pair, ad_s_on_z_eigenvector R (R.star_pair_index j) _ (ad_z_in_T R j), alpha_negation R j _ (ad_z_in_T R j), alpha_of_ad_z_eq_A, cartan_diagonal_eq_two, ad_to_end_smul]
    push_cast
    rw [neg_smul, two_smul ℂ, two_nsmul]

theorem weight_difference_connects_root_spaces (V : Submodule ℂ (vec_2 n ℂ)) (hV : Lie.Sub L V) (i j : Fin R.m) (hij : i ≠ j)
    (hA : 0 < R.A j i) :
    ∃ k, (∀ s ∈ T, R.α k s = R.α i s - R.α j s) ∧ (R.z k ∈ V → R.z j ∈ V → R.z i ∈ V) := by
  have t := root_vectors_form_sl2_triple R j
  set μ := (R.A j i).toNat with hμ
  have w_is_integral : ((μ : ℂ)) = (R.A j i : ℂ) := by
    rw [hμ]; exact_mod_cast Int.toNat_of_nonneg hA.le
  have hμ0 : 0 < μ := by omega
  have cons_le_sum_pairs : R.z i ≠ 0 := (R.existence_of_commuting_projection i).1
  have h_log_height_eq_2 : ⁅ad_to_end L (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j)), R.z i⁆ = (μ : ℂ) • R.z i := by
    rw [lie_bracket_ad_to_end, ad_s_on_z_eigenvector R i _ (ad_z_in_T R j), alpha_of_ad_z_eq_A, w_is_integral]
  have hf := sl2_weight_vector_f_nonzero t cons_le_sum_pairs μ hμ0 h_log_height_eq_2
  rw [lie_bracket_ad_to_end] at hf
  have hwz : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z (R.star_pair_index j)) *ᵥ R.z i) =
      (R.α i s - R.α j s) • (ad L ℂ (R.z (R.star_pair_index j)) *ᵥ R.z i) := by
    intro s hs
    rw [bracket_of_eigenvectors_weight_addition (R.z (R.star_pair_index j)) (R.z i) (R.α (R.star_pair_index j)) (R.α i) (ad_s_on_z_eigenvector R _) (ad_s_on_z_eigenvector R _) s hs,
      alpha_negation R j s hs]
    congr 1
    ring
  have hs₀ : ∃ s ∈ T, R.α i s - R.α j s ≠ 0 := by
    by_contra! hc
    exact hij (R.inj i j fun s hs => sub_eq_zero.mp (hc s hs))
  obtain ⟨s₀, h_s0_exists, hs₀⟩ := hs₀
  obtain ⟨k, hk, hwk⟩ := eigenvector_implies_root_space R (fun s => R.α i s - R.α j s) _ hwz s₀ h_s0_exists hs₀ hf
  refine ⟨k, hk, fun gen_ratio_in_v h_existence_6 => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwk
  have exists_integer_valued_element_sharing_kernel : ∀ r : ℕ, ((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (ad_to_end L (R.z (R.star_pair_index j)))) ^ r)
      (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (ad_to_end L (R.z j))) ^ r) (R.z i)) ∈
        ℂ ∙ R.z i := by
    intro r
    apply eigenvector_in_root_span R i
    intro s hs
    have h1 := ad_power_eigenvalue_shift (T := T) (R.z j) (R.z i) (R.α i) (R.α j) (ad_s_on_z_eigenvector R j) (ad_s_on_z_eigenvector R i) r
    have h2 := ad_power_eigenvalue_shift (T := T) (R.z (R.star_pair_index j)) _ (fun s => R.α i s + r * R.α j s) (R.α (R.star_pair_index j))
      (ad_s_on_z_eigenvector R _) h1 r s hs
    rw [h2, alpha_negation R j s hs]
    congr 1
    ring
  have hef := sl2_weight_vector_e_f_nonzero t cons_le_sum_pairs μ hμ0 h_log_height_eq_2 exists_integer_valued_element_sharing_kernel
  rw [lie_bracket_ad_to_end, lie_bracket_ad_to_end] at hef
  have hu : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.star_pair_index j)) *ᵥ R.z i)) =
      R.α i s • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.star_pair_index j)) *ᵥ R.z i)) := by
    intro s hs
    rw [bracket_of_eigenvectors_weight_addition (R.z j) _ (R.α j) (fun s => R.α i s - R.α j s) (ad_s_on_z_eigenvector R j) hwz s hs]
    congr 1
    ring
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (eigenvector_in_root_span R i _ hu)
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact hef hd.symm
  have huV : ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.star_pair_index j)) *ᵥ R.z i) ∈ V := by
    rw [← hc, Matrix.mulVec_smul]
    exact V.smul_mem c (hV _ h_existence_6 _ gen_ratio_in_v)
  have e : R.z i = d⁻¹ • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.star_pair_index j)) *ᵥ R.z i)) := by
    rw [← hd, smul_smul, inv_mul_cancel₀ moller_character_formula, one_smul]
  rw [e]
  exact V.smul_mem _ huV

end

theorem lie_submodule_span_closure : ∀ n (L : structure_alt_jac n) T (R : weight_decomposition_proximity.weight_space_structure L T) (V : Submodule ℂ (vec_2 n ℂ)), (special_mu_set L).Nonempty →
    Lie.Sub L V → (∀ j, R.z j ∈ V → R.z (R.star_pair_index j) ∈ V) → ∀ i,
      (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V := by
  intro n L T R V _ hV hng i hi
  classical
  have neg_term_relation : ∀ l j, R.A l (R.star_pair_index j) = - R.A l j := fun l j => by
    have := alpha_negation R j _ (ad_z_in_T R l)
    rw [alpha_of_ad_z_eq_A, alpha_of_ad_z_eq_A] at this
    exact_mod_cast this
  have key : ∀ N : ℕ, ∀ i (c : Fin R.m → ℤ), (∀ j, c j ≠ 0 → R.z j ∈ V) → (∑ j, (c j).natAbs) ≤ N →
      (fun k => R.A k i) = ∑ j, c j • (fun k => R.A k j) → R.z i ∈ V := by
    intro N
    induction N with
    | zero =>
      intro i c hc hN hu
      have h0 : ∀ j, c j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hN) j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp this
      have := congrFun hu i
      simp [h0, cartan_diagonal_eq_two] at this
    | succ N ih =>
      intro i c hc hN hu
      by_contra hzi
      have h2 : ∑ j, c j * R.A i j = 2 := by
        have := congrFun hu i
        rw [Finset.sum_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, cartan_diagonal_eq_two] at this
        exact this.symm
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ))
        (g := fun j => c j * R.A i j) (by simp [h2])
      have hcj : c j ≠ 0 := by
        rintro h
        simp [h] at hj
      have h_existence_6 := hc j hcj
      have gen : ∀ (j' : Fin R.m) (ε : ℤ), R.z j' ∈ V → 0 < R.A j' i →
          (fun k => R.A k j') = ε • (fun k => R.A k j) → (ε = 1 ∧ 0 < c j ∨ ε = -1 ∧ c j < 0) → R.z i ∈ V := by
        intro j' ε h_epsilon_2 hA hu' hε
        have hij : i ≠ j' := fun h => hzi (h ▸ h_epsilon_2)
        obtain ⟨k, hk, himp⟩ := weight_difference_connects_root_spaces R V hV i j' hij hA
        have pow_le_t : (fun l => R.A l k) = (fun l => R.A l i) - (fun l => R.A l j') := funext fun l => by
          have := hk _ (ad_z_in_T R l)
          rw [alpha_of_ad_z_eq_A, alpha_of_ad_z_eq_A, alpha_of_ad_z_eq_A] at this
          simp only [Pi.sub_apply]
          exact_mod_cast this
        set c' : Fin R.m → ℤ := fun l => c l - if l = j then ε else 0 with hc'
        have hsum : ∑ l, c' l • (fun k => R.A k l) = ∑ l, c l • (fun k => R.A k l) - ε • (fun k => R.A k j) := by
          simp only [hc', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have h_membership_3 : ∀ l, c' l ≠ 0 → R.z l ∈ V := by
          intro l hl
          by_cases hlj : l = j
          · rw [hlj]; exact h_existence_6
          · apply hc l
            simpa [hc', hlj] using hl
        have hlt : ∑ l, (c' l).natAbs < ∑ l, (c l).natAbs := by
          apply Finset.sum_lt_sum
          · intro l _
            by_cases hlj : l = j
            · subst hlj
              rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
              · simp only [hc', ite_true]; exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
              · simp only [hc', ite_true]
                rw [← Int.natAbs_neg, ← Int.natAbs_neg (c l)]
                exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
            · simp [hc', hlj]
          · refine ⟨j, Finset.mem_univ j, ?_⟩
            rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
            · simp only [hc', ite_true]; exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
            · simp only [hc', ite_true]
              rw [← Int.natAbs_neg, ← Int.natAbs_neg (c j)]
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
        have gen_ratio_in_v : R.z k ∈ V := ih k c' h_membership_3 (by omega) (by rw [pow_le_t, hsum, ← hu, hu'])
        exact himp gen_ratio_in_v h_epsilon_2
      rcases lt_or_gt_of_ne hcj with hneg | hpos
      · have h_entry_neg : R.A i j < 0 := by nlinarith
        have hA' : 0 < R.A i (R.star_pair_index j) := by rw [neg_term_relation]; omega
        refine hzi (gen (R.star_pair_index j) (-1) (hng j h_existence_6) (A_entry_positivity_symmetry R i _ hA') ?_ (Or.inr ⟨rfl, hneg⟩))
        funext l
        simp [neg_term_relation]
      · have h_entry_neg : 0 < R.A i j := by nlinarith
        exact hzi (gen j 1 h_existence_6 (A_entry_positivity_symmetry R i j h_entry_neg) (by simp) (Or.inl ⟨rfl, hpos⟩))
  rw [Finsupp.mem_span_image_iff_linearCombination] at hi
  obtain ⟨l, hl, hli⟩ := hi
  refine key _ i (fun j => l j) (fun j hj => ?_) le_rfl ?_
  · have : j ∈ (l.support : Set (Fin R.m)) := Finsupp.mem_support_iff.mpr hj
    exact hl this
  · rw [← hli, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul _ _

theorem lie_submodule_closure_property_lie_adjugation_intertwining_3 : auxiliary_condition_c := lie_submodule_span_closure

end almost_complex_lattice_automorphic.lie_adjugation_intertwining
