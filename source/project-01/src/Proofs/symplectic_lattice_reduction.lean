module
public import Proofs.symplectic_reduction_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

variable {g M : ℕ}

def symplectic_adjoint_transform (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def shifted_integer_vector (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def lift_to_integer_vector (c : derivation_rank_kernel_structure g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def mod_to_fin (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def reduce_vector_mod_M (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : derivation_rank_kernel_structure g M :=
  (fun j => mod_to_fin hM (v (Sum.inl j)), fun j => mod_to_fin hM (v (Sum.inr j)))

def symplectic_step_update (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : derivation_rank_kernel_structure g M) : derivation_rank_kernel_structure g M :=
  reduce_vector_mod_M hM
    (symplectic_adjoint_transform γ *ᵥ lift_to_integer_vector c + ((M / 2 : ℕ) : ℤ) • shifted_integer_vector γ)

theorem mod_fin_roundtrip (hM : 0 < M) (x : ℤ) : (((mod_to_fin hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [mod_to_fin]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem reduce_vector_mod_M_correct (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    lift_to_integer_vector (reduce_vector_mod_M hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [lift_to_integer_vector, reduce_vector_mod_M, Sum.elim_inl, Sum.elim_inr,
      mod_fin_roundtrip]

theorem bounded_vector_range (c : derivation_rank_kernel_structure g M) (i : Fin g ⊕ Fin g) :
    0 ≤ lift_to_integer_vector c i ∧ lift_to_integer_vector c i < M := by
  rcases i with j | j <;> simp only [lift_to_integer_vector, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem lift_injective_gaussian_theta_transformations :
    Function.Injective (lift_to_integer_vector : derivation_rank_kernel_structure g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [lift_to_integer_vector, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [lift_to_integer_vector, Sum.elim_inr] at this
    exact_mod_cast this

theorem symplectic_adjoint_equals_conjugation (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    symplectic_adjoint_transform γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [symplectic_adjoint_transform, J, fromBlocks_multiply, fromBlocks_neg]

theorem symplectic_inverse_property {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : symplectic_adjoint_transform γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc symplectic_adjoint_transform γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [symplectic_adjoint_equals_conjugation, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem symplectic_transpose_mul_self {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * symplectic_adjoint_transform γ = 1 :=
  mul_eq_one_comm.mp (symplectic_inverse_property hγ)

private theorem matrix_vecmul_cong {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem symplectic_cong_cancel {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (symplectic_adjoint_transform γ *ᵥ v) i ≡ (symplectic_adjoint_transform γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := matrix_vecmul_cong γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, symplectic_transpose_mul_self hγ, one_mulVec,
    one_mulVec] at this

theorem symplectic_action_injective {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (symplectic_step_update γ hM) := by
  intro c₁ c₂ h
  apply lift_injective_gaussian_theta_transformations
  have h' := congrArg lift_to_integer_vector h
  simp only [symplectic_step_update, reduce_vector_mod_M_correct] at h'
  funext i
  have infimum_related_value : lift_to_integer_vector c₁ i ≡ lift_to_integer_vector c₂ i [ZMOD M] :=
    symplectic_cong_cancel hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := bounded_vector_range c₁ i
  have h₂ := bounded_vector_range c₂ i
  unfold Int.ModEq at infimum_related_value
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at infimum_related_value

def symplectic_equiv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M :=
  Equiv.ofBijective _ (symplectic_action_injective hγ hM).bijective_of_finite

theorem symplectic_equiv_apply {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : derivation_rank_kernel_structure g M) :
    symplectic_equiv hγ hM c = symplectic_step_update γ hM c := rfl


def int_pair_to_nat_pair (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def nat_pair_to_int_vec (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def symplectic_mod2_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  int_pair_to_nat_pair fun i => (symplectic_adjoint_transform γ *ᵥ nat_pair_to_int_vec e) i % 2

private theorem nat_pair_to_int_vec_roundtrip {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    nat_pair_to_int_vec (int_pair_to_nat_pair w) = w := by
  funext i
  rcases i with j | j <;> simp only [nat_pair_to_int_vec, int_pair_to_nat_pair, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem int_vec_to_nat_pair_roundtrip (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    int_pair_to_nat_pair (nat_pair_to_int_vec e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [int_pair_to_nat_pair, nat_pair_to_int_vec]

private theorem binary_vec_bounds {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ nat_pair_to_int_vec e i ∧ nat_pair_to_int_vec e i < 2 := by
  rcases i with j | j
  · simp only [nat_pair_to_int_vec, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [nat_pair_to_int_vec, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem binary_vec_cong2_eq {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (coroot_commutes_with_other_e : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, nat_pair_to_int_vec e i ≡ nat_pair_to_int_vec e' i [ZMOD 2]) : e = e' := by
  rw [← int_vec_to_nat_pair_roundtrip e, ← int_vec_to_nat_pair_roundtrip e']
  congr 1
  funext i
  have h₁ := binary_vec_bounds he i
  have h₂ := binary_vec_bounds coroot_commutes_with_other_e i
  have := h i
  unfold Int.ModEq at this
  omega

theorem symplectic_bij_on_binary {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (symplectic_mod2_action γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      int_pair_to_nat_pair (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [int_pair_to_nat_pair]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' coroot_commutes_with_other_e h => ?_, fun e he => ?_⟩
  · apply binary_vec_cong2_eq he coroot_commutes_with_other_e
    refine symplectic_cong_cancel hγ fun i => ?_
    have := congrArg nat_pair_to_int_vec h
    simp only [symplectic_mod2_action, nat_pair_to_int_vec_roundtrip (hnn _)] at this
    exact congrFun this i
  · refine ⟨int_pair_to_nat_pair fun i => (γᵀ *ᵥ nat_pair_to_int_vec e) i % 2, hmaps _, ?_⟩
    apply binary_vec_cong2_eq (hmaps _) he
    intro i
    simp only [nat_pair_to_int_vec_roundtrip (hnn _)]
    have h₁ : (symplectic_adjoint_transform γ *ᵥ fun i => (γᵀ *ᵥ nat_pair_to_int_vec e) i % 2) i ≡
        (symplectic_adjoint_transform γ *ᵥ (γᵀ *ᵥ nat_pair_to_int_vec e)) i [ZMOD 2] :=
      matrix_vecmul_cong _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, symplectic_inverse_property hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def scaled_mod2_map (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem quotient_map_decomposition (c : derivation_rank_kernel_structure g M) :
    mod2_reduction M c = int_pair_to_nat_pair (scaled_mod2_map M (lift_to_integer_vector c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [mod2_reduction, int_pair_to_nat_pair, scaled_mod2_map, lift_to_integer_vector, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem cogredient_is_divisibility_iff (c : derivation_rank_kernel_structure g M) :
    divisibility_condition_gaussian_theta_transformations M c ↔ ∀ i, (M : ℤ) ∣ 4 * lift_to_integer_vector c i := by
  simp only [divisibility_condition_gaussian_theta_transformations, Sum.forall, lift_to_integer_vector, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem symplectic_transform_preserves_congruence {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : derivation_rank_kernel_structure g M} (hc : divisibility_condition_gaussian_theta_transformations M c) :
    divisibility_condition_gaussian_theta_transformations M (symplectic_step_update γ hM c) ∧
      mod2_reduction M (symplectic_step_update γ hM c) = symplectic_mod2_action γ (mod2_reduction M c) := by
  rw [cogredient_is_divisibility_iff] at hc ⊢
  set v := lift_to_integer_vector c
  set L := symplectic_adjoint_transform γ
  set s := shifted_integer_vector γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h_last_16 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have h_l_exists_3 : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, lift_to_integer_vector (symplectic_step_update γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [symplectic_step_update, reduce_vector_mod_M_correct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have v_le_bound_expr : ∀ i, 4 * lift_to_integer_vector (symplectic_step_update γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination h_l_exists_3 i - 2 * s i * h_last_16
  refine ⟨fun i => ⟨_, v_le_bound_expr i⟩, ?_⟩
  rw [quotient_map_decomposition, quotient_map_decomposition, symplectic_mod2_action,
    nat_pair_to_int_vec_roundtrip (fun i => by simp only [scaled_mod2_map]; omega)]
  congr 1
  funext i
  simp only [scaled_mod2_map]
  rw [v_le_bound_expr i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    matrix_vecmul_cong _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem symplectic_maps_preserve {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (derivation_rank_kernel_structure g M)) (hT : good_finset_gaussian_theta_transformations M T) :
    good_finset_gaussian_theta_transformations M (T.map (symplectic_equiv hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := symplectic_bij_on_binary hγ
  have hact := fun c (hc : c ∈ T) => symplectic_transform_preserves_congruence (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, symplectic_equiv_apply, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, symplectic_equiv_apply, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn coroot_commutes_with_other_e
    refine ⟨symplectic_equiv hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [symplectic_equiv_apply, (hact c hc).2]

end bounded_height_framework_2.gaussian_theta_transformations
