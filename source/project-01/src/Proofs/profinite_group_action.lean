import Proofs.galois_action_dual_pair

set_option autoImplicit false
noncomputable section
open abelian_variety_computability CategoryTheory MonObj Matrix Multiplicative MulAction

namespace complex_torus_lattice.P.canonical_dual_property

section
variable {germ_at_zero β : Type} [Group germ_at_zero] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : complex_torus_lattice.modular_family_torsion →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp complex_torus_lattice.modular_family_torsion.subtype

theorem eval_map_matrix {κ : Type} (n : ℕ+) (u : Matrix κ β complex_torus_lattice.modular_family_torsion) : complex_torus_lattice.decode_index n u = u.map (ev n) := rfl

def sigma_fst_is_type_fn (L : complex_torus_lattice.graded_system germ_at_zero β) (n : ℕ+) : MulAction germ_at_zero (β → ZMod n) where
  smul s p := complex_torus_lattice.decode_index n (L.ρ s) *ᵥ p
  one_smul p := by
    change complex_torus_lattice.decode_index n (L.ρ 1) *ᵥ p = p
    rw [map_one, eval_map_matrix, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change complex_torus_lattice.decode_index n (L.ρ (s * t)) *ᵥ p = complex_torus_lattice.decode_index n (L.ρ s) *ᵥ (complex_torus_lattice.decode_index n (L.ρ t) *ᵥ p)
    rw [map_mul, eval_map_matrix, eval_map_matrix, eval_map_matrix, Matrix.map_mul, mulVec_mulVec]

def pm (L : complex_torus_lattice.graded_system germ_at_zero β) (n : ℕ+) : germ_at_zero →* Equiv.Perm (β → ZMod n) :=
  letI := sigma_fst_is_type_fn L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul germ_at_zero)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem perm_zmod_functions_apply (L : complex_torus_lattice.graded_system germ_at_zero β) (n : ℕ+) (s : germ_at_zero) (p : β → ZMod n) :
    pm L n s p = complex_torus_lattice.decode_index n (L.ρ s) *ᵥ p := rfl
end

theorem p_group_fixed_point_bound {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have h_forall_k_j : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have h_g_bound_2 : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd h_forall_k_j)
  have kernel_nonzero : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := kernel_nonzero.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos h_g_bound_2

theorem holds_operator_norm_indicator_properties {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {g : ℕ} (Φ : complex_torus_lattice.dual_basis_structure_galois_valuation_descent A g) (n : ℕ+) (s : complex_torus_lattice.stabilizer_of_intermediate_field K)
    (h : ∀ P : complex_torus_lattice.main_structure_unitary_approximation_setup A, P ^ (n : ℕ) = 1 → complex_torus_lattice.H_det_one s P = P) (p : matrix_quadratic_form_bounds.fin_g_coproduct g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.unit_product_from_list n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [perm_zmod_functions_apply]
  exact (ofAdd.injective ((Φ.unit_product_from_list n).1 e)).symm

theorem F_b_relation {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {g : ℕ} (Φ : complex_torus_lattice.dual_basis_structure_galois_valuation_descent A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (complex_torus_lattice.stabilizer_of_intermediate_field K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : complex_torus_lattice.main_structure_unitary_approximation_setup A, P ^ (n : ℕ) = 1 → complex_torus_lattice.H_det_one (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : complex_torus_lattice.main_structure_unitary_approximation_setup A | IsOfFinOrder P ∧ ∀ s ∈ H, complex_torus_lattice.H_det_one s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, h_exp_bound_17, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s h_exp_bound_17
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (holds_operator_norm_indicator_properties Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (matrix_quadratic_form_bounds.fin_g_coproduct g) ≠ 0 := by
    simp only [matrix_quadratic_form_bounds.fin_g_coproduct, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : matrix_quadratic_form_bounds.fin_g_coproduct g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (matrix_quadratic_form_bounds.fin_g_coproduct g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.unit_product_from_list n).1 h)
  refine (p_group_fixed_point_bound n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [perm_zmod_functions_apply, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.unit_product_from_list n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s h_exp_bound_17 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ h_exp_bound_17⟩
    rw [perm_zmod_functions_apply] at e
    show complex_torus_lattice.H_det_one s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end complex_torus_lattice.P.canonical_dual_property

open abelian_variety_computability in
theorem complex_torus_lattice.P.main_result_under_hypothesis (hW : complex_torus_lattice.evaluation_continuity_factorization) : complex_torus_lattice.canonical_dual_property := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := complex_torus_lattice.P.canonical_dual_property.F_b_relation Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (complex_torus_lattice.stabilizer_of_intermediate_field K) {ζ : algebraic_closure_Q_abelian_variety_classification | IsOfFinOrder ζ})
    (fun s h_exp_bound_17 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 h_exp_bound_17 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : complex_torus_lattice.main_structure_unitary_approximation_setup A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (complex_torus_lattice.stabilizer_of_intermediate_field K) {ζ : algebraic_closure_Q_abelian_variety_classification | IsOfFinOrder ζ}, complex_torus_lattice.H_det_one s P = P} ⊆
      {P : complex_torus_lattice.main_structure_unitary_approximation_setup A | IsOfFinOrder P ∧
        ∀ s : algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification, (∀ x, complex_torus_lattice.is_algebraic_conjugate x → s x = x) → complex_torus_lattice.H_det_one s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
