import Proofs.unit_separated_ring
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : lie_algebra_basis_structure l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : sq_matrix n R} {y h d : vec_2 n R} {k : ℕ}

variable (H R) in
def vanishing_submodule_algebraic_group_decomposition (S : Set (Fin l → ℤ)) : Submodule R (vec_2 n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def peirce_condition (S : Set (Fin l → ℤ)) : Submonoid (sq_matrix n R) where
  carrier := {g | ∀ y ∈ vanishing_submodule_algebraic_group_decomposition H R S, g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem single_in_vanishing {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ vanishing_submodule_algebraic_group_decomposition H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem mulVec_preserves_vanishing (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R S) : g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem stabilizer_char : g ∈ peirce_condition H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (single_in_vanishing f) a c, fun e _ => mulVec_preserves_vanishing e⟩
theorem mulVec_composite_vanishing (hg : g ∈ approx_condition_A H R S) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H R S'' :=
  mulVec_preserves_vanishing (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem nearest_vanishing_decomp (S) (y : vec_2 n R) : ∃ v ∈ vanishing_submodule_algebraic_group_decomposition H R S, v - y ∈ vanishing_submodule_algebraic_group_decomposition H R Sᶜ ∧ ∀ S', y ∈ vanishing_submodule_algebraic_group_decomposition H R S' → v ∈ vanishing_submodule_algebraic_group_decomposition H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem complementary_intersection_trivial (a : y ∈ vanishing_submodule_algebraic_group_decomposition H R S) (b : y ∈ vanishing_submodule_algebraic_group_decomposition H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def positive_dot_set (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def differential_matrix_data (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem nonneg_stabilizer_decomposition (hg : g ∈ approx_condition_A H R (differential_matrix_data ν)) : g ∈ peirce_condition H R (positive_dot_set ν) ∧ g ∈ peirce_condition H R (positive_dot_set (-ν))ᶜ :=
  ⟨fun _ a => mulVec_composite_vanishing hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => mulVec_composite_vanishing hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [positive_dot_set, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem hypothesis_structure_nonzero_weights.mem_unipotent_of_mem_congruous (γ : hypothesis_structure_nonzero_weights H R) {A : Subring R} (hu : u ∈ p_adic_field_data H Λ A ν) : u ∈ approx_condition_A H R (differential_matrix_data ν) := (γ.unipotent_le_weight_submonoid (fun _ _ a => a.2.le) hu).2

theorem a1_2 (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R S) {a} (e : -H.wt a ∉ S) : (transpose_relation H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), ad_trace_bilinear_form]
  exact Finset.sum_eq_zero fun b _ => weight_support_mul (S'' := {0}ᶜ) (ad_single_in_weight_support (S := {H.wt a}) rfl) (ad_vanishing_in_weight_support hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem hypothesis_structure_nonzero_weights.ad_injective_via_dot_product (γ : hypothesis_structure_nonzero_weights H R) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ peirce_condition H R S') : g ∈ peirce_condition H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := nearest_vanishing_decomp (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact a1_2 v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, a1_2 v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.transpose_relation e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (a1_2 hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (single_in_vanishing ((s _).2 f)) b c) _

theorem hypothesis_structure_nonzero_weights.exists_unipotent_decomposition_step (γ : hypothesis_structure_nonzero_weights H R) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ν k)) : ∃ u ∈ p_adic_field_data H Λ ⊤ ν, u - 1 - ad H.L R y ∈ approx_condition_A H R (tower_10_pow_100 Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ tower_10_pow_100 Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ tower_10_pow_100 Λ ν 0 := by simp [s]
  have := (γ.perturbation_filtration hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : vec_2 n R) = 1 by simp [F, x_at_zero_is_one], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← ad_linear_expansion] at this
  exact ⟨_, γ.up_positive_definite_criterion.2 (γ.monomial_in_augmentation_invertible hS h1 y).1, this⟩
theorem hypothesis_structure_nonzero_weights.galois_image_membership (γ : hypothesis_structure_nonzero_weights H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) (hu : ∀ a, H.wt a ∈ tower_10_pow_100 Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ν 0)) : ∃ u ∈ p_adic_field_data H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ p_adic_field_data H Λ ⊤ ν, u *ᵥ y - h ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, double_submodule_via_product⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at double_submodule_via_product
      obtain ⟨t, t1, t2⟩ := γ.exists_unipotent_decomposition_step (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (double_submodule_via_product a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (mulVec_composite_vanishing t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (mulVec_composite_vanishing (γ.up_positive_definite_criterion.1 t1).2 double_submodule_via_product fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ tower_10_pow_100 Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), ad_antisymmetric_simultaneous_diagonalization_lie, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ tower_10_pow_100 Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, double_submodule_via_product a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem unit_separated_ring.at_4 (γ : unit_separated_ring H R) : ∃ h d : vec_2 n R, ad H.L R h = diagonal d ∧ h ∈ vanishing_submodule_algebraic_group_decomposition H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.ad_surjective (ad_commutes_with_diag fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, digit_weighted_with_piecewise_gamma, dotProduct], fun _ => γ.support_function_set (e ▸ diag_in_weight_zero_space _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.constant_direction_field.sub_module_action_property f
  have := hμ a b fun t => by have := c.delta_eq_difference; rw [← t, c.two] at this; omega
  rw [c.neg_2, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem unit_separated_ring.approximate_function (γ : unit_separated_ring H R) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (hs : g ∈ approx_condition_A H R Λ)
    (surjectivity_alpha : ∀ v, ∃ y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ν)ᶜ, g *ᵥ y - v ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ν)) (inj : ∀ y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ν)ᶜ, g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ν) → y = 0) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ ν, ∃ u' ∈ p_adic_field_data H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ peirce_condition H R (positive_dot_set ν)ᶜ ∧ g' * u' ∈ peirce_condition H R (positive_dot_set ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.at_4
  obtain ⟨y0_in_domain_X, a1, a2⟩ := surjectivity_alpha h
  obtain ⟨y, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := nearest_vanishing_decomp (H := H) Λ y0_in_domain_X
  obtain ⟨u, u1, double_submodule_via_product⟩ := γ.galois_image_membership (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (filtration_element_nonzero_algebraic_group_decomposition f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y y0_in_domain_X, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact mulVec_composite_vanishing (S'' := (Λ : Set _)ᶜ) hs k_leq_R_bound (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, mulVec_composite_vanishing hs bound_iterated (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := γ.U_has_inverses u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', h_snd_bound, one_mul, mul_eq_one_comm.1 e]
  have injective_comp_x : ∀ y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ν)ᶜ, (u * g) *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ν) → y = 0 := fun y a b => inj y a (by
    have := (nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous triple_product_of_t_minus_one_is_zero)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, h_snd_bound, one_mul] at this)
  have k : g' * u' ∈ peirce_condition H R (positive_dot_set ν)ᶜ := stabilizer_char.2 fun a b p q => by
    obtain ⟨z, integer_matrix_one, total_scale⟩ := surjectivity_alpha (u' *ᵥ Pi.single b 1)
    replace total_scale := (nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous u1)).1 _ total_scale
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at total_scale
    have power_p_minus_one_in_closure : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : vec_2 n R) s := fun s => by
      rw [mulVec_sub, ((γ.up_positive_definite_criterion.1 u1).1.mul hm).commutator_x, ← mulVec_mulVec y, double_submodule_via_product, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [injective_comp_x _ (sub_mem (mulVec_composite_vanishing (ad_vanishing_in_weight_support (card_le_two_pow_T _ a1)) integer_matrix_one fun v p w q => by
      simp only [positive_dot_set, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ integer_matrix_one))
      fun s f => by rw [power_p_minus_one_in_closure, total_scale s f, mul_zero], mulVec_zero] at power_p_minus_one_in_closure
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (complementary_intersection_trivial total_scale fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (power_p_minus_one_in_closure s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [integer_matrix_one a p] using (congrFun this a).symm
  refine ⟨u, u1, u', triple_product_of_t_minus_one_is_zero, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := nearest_vanishing_decomp (H := H) (positive_dot_set ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (injective_comp_x _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (positive_dot_set ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem sum_sum_elim_split (f : Fin n → R) (e : ∀ b, H.wt b ∈ positive_dot_set (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [positive_dot_set] using b.2), add_zero]
theorem count_in_set {v : Fin l → ℤ} : v ∉ positive_dot_set (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [positive_dot_set]
theorem lead_mul_of_cone_membership (e : g ∈ peirce_condition H R (positive_dot_set (-ν)) ∨ g' ∈ peirce_condition H R (positive_dot_set (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => sum_sum_elim_split _ fun c f => e.elim (fun e => mul_eq_zero_of_left (stabilizer_char.1 e _ _ (count_in_set.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (stabilizer_char.1 e _ _ (not_not.2 f) (count_in_set.2 b.2)))
theorem lead_one_eq_one : lead H ν (1 : sq_matrix n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem lead_unit_from_inverse_and_weight (e : g * g' = 1) (f : g ∈ peirce_condition H R (positive_dot_set (-ν)) ∨ g ∈ peirce_condition H R (positive_dot_set (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← lead_mul_of_cone_membership (Or.inl f), e, lead_one_eq_one]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← lead_mul_of_cone_membership (Or.inr f), mul_eq_one_comm.1 e, lead_one_eq_one])
theorem lead_map_commutes {R' : Type} [CommRing R'] (φ : R →+* R') (g : sq_matrix n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem unit_separated_ring.tower_one_lower_bound (γ : unit_separated_ring H R) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (hs : g ∈ approx_condition_A H R Λ) (hs' : g' ∈ approx_condition_A H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ (-ν), ∃ u' ∈ p_adic_field_data H Λ ⊤ ν, ∃ m, Lie.is_good_transform H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have choice_q_H_pi_bound : ∀ y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => sum_sum_elim_split _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero, matrix_right_inverse, matrix_left_inverse⟩ := γ.approximate_function (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set (-ν))ᶜ := fun b f => dif_neg (mt count_in_set.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((choice_q_H_pi_bound _ p ⟨a, count_in_set.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => complementary_intersection_trivial (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← choice_q_H_pi_bound y p, mulVec_zero]; exact q b (count_in_set.2 b.2))) ⟨a, count_in_set.1 f⟩) p
  have m1 := (γ.up_positive_definite_criterion.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, triple_product_of_t_minus_one_is_zero]
  have e2 := mul_eq_one_comm.1 e1
  have unit_shift_lemma := γ.ad_injective_via_dot_product (S := positive_dot_set ν) m1 e1 (by simp [positive_dot_set]) matrix_left_inverse
  have pair_four_eq_neg_2 := γ.ad_injective_via_dot_product (S := positive_dot_set ν) (m1.action_preserves_membership e1) e2 (by simp [positive_dot_set]) matrix_right_inverse
  obtain ⟨w, w_of_EE_identity, w', w_of_WEx_identity, W_cubed_zero, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := γ.approximate_function (ν := ν) (Λ := Λ) (m1.action_preserves_membership e1) e2
    (weight_support_mul hs' (γ.group_G_le_weight_submonoid (mem_G_of_mem_G_prime double_submodule_via_product)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := nearest_vanishing_decomp (H := H) (positive_dot_set ν)ᶜ ((u * g) *ᵥ v)
      have := pair_four_eq_neg_2 _ (compl_compl (positive_dot_set ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => complementary_intersection_trivial (by have := unit_shift_lemma _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have double_poly_map := m1.mul (γ.up_positive_definite_criterion.1 w_of_WEx_identity).1
  have W_Ex_zero_if_EE_eigen := mul_eq_one_comm.1 W_cubed_zero
  have g_inverse_lipschitz : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', W_Ex_zero_if_EE_eigen, one_mul, e1]
  refine ⟨u', double_submodule_via_product, w, w_of_EE_identity, _, ⟨IsUnit.of_mul_eq_one _ g_inverse_lipschitz, double_poly_map⟩, by
    rw [mul_assoc, mul_assoc, W_Ex_zero_if_EE_eigen, mul_one, ← mul_assoc, mul_eq_one_comm.1 triple_product_of_t_minus_one_is_zero, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ peirce_condition H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (stabilizer_char.1 k a b c p) : H.wt a ∈ S)
  have q_bracket_bound := q bounded_isotropic_set_cardinality
  have pm_identity := q (γ.ad_injective_via_dot_product (S := positive_dot_set (-ν)) double_poly_map g_inverse_lipschitz (by simp [positive_dot_set]) K_difference_in_span)
  have ev_negation_identity := q (mul_mem unit_shift_lemma (nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous w_of_WEx_identity)).1)
  have four_arg_typed_product := q (mul_mem matrix_right_inverse (nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous w_of_WEx_identity)).2)
  simp only [positive_dot_set, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (ev_negation_identity c)]
theorem hypothesis_structure_nonzero_weights.lead_is_unit_of_unipotent_times_block_diagonal (γ : hypothesis_structure_nonzero_weights H R) {A : Subring R} {u' m : sq_matrix n R} (hu : u ∈ p_adic_field_data H Λ A (-ν)) (hu' : u' ∈ p_adic_field_data H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have matrix_right_inverse := (nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous hu)).1
  have matrix_left_inverse := (nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous hu')).2
  rw [lead_mul_of_cone_membership (Or.inr matrix_left_inverse), lead_mul_of_cone_membership (Or.inl matrix_right_inverse)]
  exact ((lead_unit_from_inverse_and_weight (γ.U_has_inverses hu).choose_spec.2.1 (Or.inl matrix_right_inverse)).mul (lead_unit_from_inverse_and_weight hm.exists_right_inv.choose_spec (Or.inl
    (stabilizer_char.2 fun a b p q => e a b fun t => (count_in_set.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [positive_dot_set] using q)))))))).mul (lead_unit_from_inverse_and_weight (γ.U_has_inverses hu').choose_spec.2.1 (Or.inr matrix_left_inverse))

theorem ad_of_zero_weight_is_diagonal (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.torus_is_cartan_subalgebra i b f)
  simp [show H.L.c i a b = 0 by simpa [ad_single_basis_image, e] using (congrFun hz a).symm]
theorem hypothesis_structure_nonzero_weights.weight_zero_component_of_product (γ : hypothesis_structure_nonzero_weights H R) (hu : u ∈ p_adic_field_data H Λ ⊤ ν) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using mulVec_composite_vanishing (γ.up_positive_definite_criterion.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => filtration_element_nonzero_algebraic_group_decomposition c e
theorem unit_separated_ring.gamma_component_divisibility (γ : unit_separated_ring H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (hs : g ∈ approx_condition_A H R Λ) (hs' : g' ∈ approx_condition_A H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ (-ρ), ∃ u' ∈ p_adic_field_data H Λ ⊤ ρ, ∃ m, Lie.is_good_transform H.L m ∧ g = u * m * u' ∧ m ∈ approx_condition_A H R {0} := by
  obtain ⟨u, u1, w, w_of_EE_identity, m, m1, rfl, double_poly_map⟩ := γ.tower_one_lower_bound (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [lead_map_commutes, h1, lead_one_eq_one]; exact isUnit_one))
  refine ⟨u, u1, w, w_of_EE_identity, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.at_4
  obtain ⟨w', w_of_WEx_identity, W_cubed_zero, -⟩ := γ.U_has_inverses w_of_EE_identity
  have h2 : m *ᵥ h ∈ vanishing_submodule_algebraic_group_decomposition H R {0} := mulVec_preserves_vanishing (fun a b p q => double_poly_map a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.weight_zero_component_of_product u1 h2 c, ← γ.weight_zero_component_of_product w_of_WEx_identity h0 c, mulVec_mulVec, ← mul_one (u * m), ← W_cubed_zero, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [ad_of_zero_weight_is_diagonal h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (ad_of_zero_weight_is_diagonal h0))) a, map_sum, map_mul, h3]

end almost_complex_lattice_automorphic.algebraic_group_decomposition
