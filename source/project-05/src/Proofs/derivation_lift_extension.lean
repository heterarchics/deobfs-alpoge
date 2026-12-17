module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup)

private theorem derivation_q_lift_from_se {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem derivation_q_lift_from_f {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem transcendence_data_transcendence_setup.derivation_sum_decomposition {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivation_component D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (C := Ω) (K := Ω) hbasis
  have exp_nilpotent_intertiner : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, exp_nilpotent_intertiner]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose exponential_bound_k_bounded_field_degree_framework heE using fun k => derivation_q_lift_from_se S (e k)
  have h_tuple_eq_2 : ∀ (D : Derivation S.E Ω Ω) b, S.derivation_component D P b = S.ω.gen_element_of_index_schanuel_main_existence b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.p_map_decomposition S.homogeneous b (D.restrictScalars S.k) Γ.map_4 Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds
  have deriv_leibniz_rule : ∀ (D : Derivation S.E Ω Ω) b, S.derivation_component D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => h_tuple_eq_2 D b
  have h_linear_map_2 : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.derivation_component D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.derivation_component (exponential_bound_k_bounded_field_degree_framework k) P b := by
    intro D i
    obtain ⟨D₀, h_eventually_2⟩ := derivation_q_lift_from_f D
    have norm_sum_pos : ∀ l, D (ξ l) = ∑ k, D (y k) * exponential_bound_k_bounded_field_degree_framework k (ξ l) := fun l => by
      rw [← h_eventually_2, exp_nilpotent_intertiner]
      simp only [h_eventually_2, heE]
    simp only [deriv_leibniz_rule, Algebra.smul_def, norm_sum_pos, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inl j)) P b with hτ
  have h_exp_bound_zero : ∀ (s : Γ.T) j, exponential_bound_k_bounded_field_degree_framework (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ s i, ∑ b, Γ.lam i b • S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (h_exp_bound_zero s)
  have group_convolution_form : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivation_component D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [h_linear_map_2, Fintype.sum_sum_type]
    simp only [house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, exponential_bound_k_bounded_field_degree_framework (Sum.inr s) (S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inl j)) P b) =
        exponential_bound_k_bounded_field_degree_framework (Sum.inl j) (S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inr s)) P b) := by
      intro b
      have h : exponential_bound_k_bounded_field_degree_framework (Sum.inr s) (S.ω.gen_element_of_index_schanuel_main_existence b o ξ (exponential_bound_k_bounded_field_degree_framework (Sum.inl j))) -
          exponential_bound_k_bounded_field_degree_framework (Sum.inl j) (S.ω.gen_element_of_index_schanuel_main_existence b o ξ (exponential_bound_k_bounded_field_degree_framework (Sum.inr s))) =
          S.ω.gen_element_of_index_schanuel_main_existence b o ξ (fun x => exponential_bound_k_bounded_field_degree_framework (Sum.inr s) (exponential_bound_k_bounded_field_degree_framework (Sum.inl j) x) - exponential_bound_k_bounded_field_degree_framework (Sum.inl j) (exponential_bound_k_bounded_field_degree_framework (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds b ((exponential_bound_k_bounded_field_degree_framework (Sum.inr s)).restrictScalars S.k) ((exponential_bound_k_bounded_field_degree_framework (Sum.inl j)).restrictScalars S.k)
      rw [h_tuple_eq_2, h_tuple_eq_2, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, exponential_bound_k_bounded_field_degree_framework (Sum.inr s) (Γ.lam i b • S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inl j)) P b)
        = ∑ b, exponential_bound_k_bounded_field_degree_framework (Sum.inl j) (Γ.lam i b • S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = exponential_bound_k_bounded_field_degree_framework (Sum.inl j) (∑ b, Γ.lam i b • S.derivation_component (exponential_bound_k_bounded_field_degree_framework (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (fun D => ?_)
    obtain ⟨D₀, h_eventually_2⟩ := derivation_q_lift_from_f D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [h_eventually_2]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← h_eventually_2, exp_nilpotent_intertiner, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [group_convolution_form]
  simp only [ht]

end valuation_height_bounds_4.derivation_height_main.number_field_setup
