import Proofs.finite_place_constraint_basis
import Proofs.integral_lattice_basis_det
import Proofs.place_valuation_bounds
import Proofs.finite_place_lattice_structure
import Proofs.matrix_height_bounds
import Proofs.finite_place_integrality
import Proofs.matrix_valuation_determinant

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace valuation_mul_diagonal_scalar

theorem rel_index_product_multiplicative {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def fin_succ_add_equiv_split (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem block_diag_matrix_first_row (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (block_diagonal_extend d B *ᵥ a) 0 = d * a 0 := by
  simp [block_diagonal_extend, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem block_diag_matrix_tail_rows (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (block_diagonal_extend d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [block_diagonal_extend, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem finite_place_succ_decomposition (w : FinitePlace F) :
    valuation_unit_ball_addsubgroup (n + 1) w = ((valuation_unit_ball_addsubgroup 1 w).prod (valuation_unit_ball_addsubgroup n w)).comap (fin_succ_add_equiv_split F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem finite_place_block_diag_decomposition (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    valuation_ball_comap_matrix w (block_diagonal_extend d B) =
      ((valuation_ball_comap_matrix w !![d]).prod (valuation_ball_comap_matrix w B)).comap (fin_succ_add_equiv_split F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((block_diagonal_extend d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, block_diag_matrix_first_row, block_diag_matrix_tail_rows]
  simp [Matrix.mulVec, dotProduct]

end valuation_mul_diagonal_scalar

theorem valuation_mul_diagonal_scalar_theorem : valuation_mul_diagonal_scalar := by
  intro F _ _ n w d B
  unfold valuation_index_witt_vector_valuation_filtration_3
  change (valuation_unit_ball_addsubgroup (n + 1) w).relIndex (valuation_ball_comap_matrix w (block_diagonal_extend d B)) =
    (valuation_unit_ball_addsubgroup 1 w).relIndex (valuation_ball_comap_matrix w !![d]) * (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B)
  rw [valuation_mul_diagonal_scalar.finite_place_succ_decomposition, valuation_mul_diagonal_scalar.finite_place_block_diag_decomposition,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (valuation_mul_diagonal_scalar.fin_succ_add_equiv_split F n).symm.injective,
    valuation_mul_diagonal_scalar.rel_index_product_multiplicative]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace integral_matrix_smith_normal_form

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem matrix_val_bound_mul {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem matrix_val_bound_mul_closed {U V : Matrix (Fin n) (Fin n) F} (hU : is_integral_matrix w U)
    (hV : is_integral_matrix w V) : is_integral_matrix w (U * V) :=
  ⟨matrix_val_bound_mul w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem permutation_matrix_val_bound (σ : Equiv.Perm (Fin n)) :
    is_integral_matrix w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def lower_unitriangular_matrix (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def upper_unitriangular_matrix (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem lower_unitriangular_weight_bound (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    is_integral_matrix w (lower_unitriangular_matrix c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [lower_unitriangular_matrix, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [lower_unitriangular_matrix]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [lower_unitriangular_matrix, hij'.ne, hj]

theorem upper_unitriangular_weight_bound (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    is_integral_matrix w (upper_unitriangular_matrix c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [upper_unitriangular_matrix, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [upper_unitriangular_matrix]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [upper_unitriangular_matrix, hij'.ne', hi]

theorem identity_weight_bound : is_integral_matrix w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem division_weight_bound {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem gaussian_elimination_step (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    lower_unitriangular_matrix (fun i => -(C i 0 / C 0 0)) * C * upper_unitriangular_matrix (fun k => -(C 0 k / C 0 0)) =
      block_diagonal_extend (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, lower_unitriangular_matrix, upper_unitriangular_matrix, block_diagonal_extend,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end integral_matrix_smith_normal_form

open integral_matrix_smith_normal_form in
theorem integral_matrix_smith_normal_form_exists : integral_matrix_smith_normal_form := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, identity_weight_bound w, identity_weight_bound w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [block_diagonal_extend, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_c_def_3
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_c_def_3, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have valuation_compat_2 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have weight_bound_3 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, valuation_compat_2]; exact hmax (σ i, τ k)
  have integral_elements : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := valuation_compat_2 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (weight_bound_3 i k) (apply_nonneg w _)
  refine ⟨lower_unitriangular_matrix (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * upper_unitriangular_matrix (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    matrix_val_bound_mul_closed w (lower_unitriangular_weight_bound w _ fun i => hquot i 0) (permutation_matrix_val_bound w σ),
    matrix_val_bound_mul_closed w (permutation_matrix_val_bound w τ) (upper_unitriangular_weight_bound w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← gaussian_elimination_step C hp, h_c_def_3]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (integral_elements _ _) ?_)
    rw [map_neg_eq_map]
    exact division_weight_bound w (integral_elements _ _) (weight_bound_3 _ _)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace place_valuation_row_bound

variable {F ι : Type} [Field F] {n : ℕ}

theorem finite_place_sum_bound_place_valuation_row_bound [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem matrix_vec_mul_row_expansion (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end place_valuation_row_bound

open place_valuation_row_bound in
theorem alias_matrix_row_expansion : place_valuation_row_bound := by
  intro hInj h_param_5 F ι _ _ _ _ n M Φ w hM det_bound_divisibility hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit det_bound_divisibility))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_param_5 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [bounded_set_for_places, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v boolean_component_weight l
    rw [boolean_component_weight]
    obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hrows l
    rw [matrix_vec_mul_row_expansion _ τ l c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a]
    exact finite_place_sum_bound_place_valuation_row_bound w c _ hc h1

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

theorem submatrix_subgroup_implies_index_lower_bound : submatrix_and_subgroup_implies_final := by
  intro h_intro_16 h_intro_var_13 F ι _ _ _ _ n M Φ G w o hG hinj det_bound_divisibility hint hbound
  obtain ⟨τ, hτ, -, h_set_eq_singleton⟩ := h_intro_16 F ι n M Φ w hinj det_bound_divisibility hint
  have h_third := h_intro_var_13 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_set_eq_singleton) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_third

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix integrality_statement

namespace subgroup_chain_property

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem matrix_vec_mul_valuation_bound (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one_finite_place_integral_bounds w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem diagonal_entry_le_one {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ finite_place_constraint_set M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def integral_element_to_ring_of_integers (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem integral_element_coeq (x : F) (hx : IsIntegral ℤ x) : (integral_element_to_ring_of_integers x hx : F) = x := rfl

theorem index_nonzero_subgroup (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((integral_vectors_add_subgroup F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (integral_element_to_ring_of_integers ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have existence_of_differentiable_determinant_function : f.ker ≤ (integral_vectors_add_subgroup F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((integral_element_to_ring_of_integers _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [integral_element_coeq] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le existence_of_differentiable_determinant_function)

end subgroup_chain_property

open subgroup_chain_property in
theorem is_witt_vector_valuation_filtration_3_3 : subgroup_chain_property := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => matrix_vec_mul_valuation_bound w _ a (diagonal_entry_le_one hunit w) ?_ l,
      fun w _ k => integral_implies_finite_place_le_one w (ha' k)⟩
    exact fun k => integral_implies_finite_place_le_one w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact matrix_vec_mul_valuation_bound w _ a (diagonal_entry_le_one hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := main_integral_finite_place_equivalence F ι n M Φ S hst
    refine index_nonzero_subgroup G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open scoped Classical

namespace matrix_valuation_unit_ball
open integrality_statement
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem matrix_vec_mul_valuation_bound_iff (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ valuation_ball_comap_matrix w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem matrix_vec_mul_valuation_bound (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one_finite_place_integral_bounds w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem instance_matrix_valuation_unit_ball : det_valuation_implies_subgroup_bound := by
  intro hA h_local_bound F _ _ n B w G hG det_bound_divisibility hB
  have h_mem_iff : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ valuation_unit_ball_addsubgroup n w = integral_vectors_add_subgroup F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_mem_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine finite_place_le_one_implies_integral fun v => ?_
      by_cases boolean_component_weight : v = w
      · subst boolean_component_weight; exact h2 k
      · exact h1 v boolean_component_weight k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => integral_implies_finite_place_le_one v (ha k)
      exact ⟨⟨matrix_vec_mul_valuation_bound w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ valuation_unit_ball_addsubgroup n w = valuation_ball_comap_matrix w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_mem_iff a).mp ha).1
      · exact matrix_vec_mul_valuation_bound w B hB a ha
    · intro x hx
      choose a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer using fun k => hA F w (x k)
      have hxa : x - a ∈ valuation_unit_ball_addsubgroup n w := fun k => imaginary_part_inequality k
      have haG : a ∈ G := by
        refine (h_mem_iff a).mpr ⟨fun r => ?_, fun v boolean_component_weight k => main_implication_one_holds_number_theoretic_transfer k v boolean_component_weight⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((matrix_vec_mul_valuation_bound_iff w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact matrix_vec_mul_valuation_bound w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_local_bound F n w B det_bound_divisibility hB
  rw [← hcard, valuation_index_witt_vector_valuation_filtration_3]
  apply le_of_eq
  change ((valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B) : ℝ) = ((integral_vectors_add_subgroup F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end matrix_valuation_unit_ball

theorem instance_witt_vector_valuation_filtration_3_2 : matrix_valuation_unit_ball :=
  main_result_10 namespace_instance_witt_vector_valuation_filtration_3
    (height_bound_derivation_conclusion norm_attainment_statement_witt_vector_valuation_filtration_3_2 rows_span_full_corollary maximal_determinant_submatrix_exists_witt_vector_valuation_filtration_3_3 (approximation_implies_successive_minima_witt_vector_valuation_filtration_3_4 main_module_claim)
      (lattice_bound_derivation_witt_vector_valuation_filtration_3_3 main_integral_finite_place_equivalence lattice_and_region_are_additive_subgroups is_witt_vector_valuation_filtration_3_3
        (index_lower_bound_from_place_witt_vector_valuation_filtration_3_3 weak_approximation_property_main finite_places_index_one_dim main_theorem_14 valuation_mul_diagonal_scalar_theorem
          integral_matrix_smith_normal_form_exists holds_witt_vector_valuation_filtration_3_3 matrix_valuation_unit_ball.instance_matrix_valuation_unit_ball rows_span_full_corollary
          maximal_determinant_submatrix_exists_witt_vector_valuation_filtration_3_3 alias_matrix_row_expansion submatrix_subgroup_implies_index_lower_bound)
        index_multiplicativity_proof integral_subgroup_lattice_bound_holds) number_field_discriminant_inequality)

end bounded_height_framework.witt_vector_valuation_filtration

end
