import Proofs.dual_lattice_height_bounds

open vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Module
noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace dual_action_pairing

variable {m : ℕ}

theorem dual_action_eq_mulVec_add (τ : Matrix (Fin m) (Fin m) ℂ) (a : pair_of_rational_vectors (Fin m)) :
    ring_automorphism_lifting.K.affine_transform τ (replace_form a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def dual_addMonoidHom (τ : Matrix (Fin m) (Fin m) ℂ) : pair_of_rational_vectors (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => ring_automorphism_lifting.K.affine_transform τ (replace_form a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [dual_action_eq_mulVec_add, dual_action_eq_mulVec_add, dual_action_eq_mulVec_add, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem dual_hom_apply (τ : Matrix (Fin m) (Fin m) ℂ) (a : pair_of_rational_vectors (Fin m)) :
    dual_addMonoidHom τ a = ring_automorphism_lifting.K.affine_transform τ (replace_form a) := rfl

theorem dual_sum_decompose (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.affine_transform τ q = dual_addMonoidHom τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [dual_hom_apply, dual_action_eq_mulVec_add]
  ext i
  simp [Dual.affine_transform, fromCols_mulVec, Function.comp_def]

theorem dual_sum_elim_eq_hom (τ : Matrix (Fin m) (Fin m) ℂ) (b : pair_of_rational_vectors (Fin m)) :
    Dual.affine_transform τ (Sum.elim b.1 b.2) = dual_addMonoidHom τ b := by
  rw [dual_sum_decompose, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem pairing_sum_decompose (l q : Fin m ⊕ Fin m → ℚ) :
    swap_properties l q = alternating_dot_product (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [swap_properties, alternating_dot_product, dotProduct, Finset.sum_sub_distrib]

theorem pairing_antisymmetric_dual_action_pairing (a b : pair_of_rational_vectors (Fin m)) : alternating_dot_product a b = -alternating_dot_product b a := by
  unfold alternating_dot_product
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem dual_image_in_range {τ : Matrix (Fin m) (Fin m) ℂ} {b : pair_of_rational_vectors (Fin m)} (h : b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) :
    complex_intertwiner τ 1 (dual_addMonoidHom τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [dual_sum_decompose]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem dual_range_characterization {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : complex_intertwiner τ 1 z) :
    ∃ b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (Fin m), z = dual_addMonoidHom τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [dual_sum_decompose]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def eval_succ_poly {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem block_transform_commutes_hom {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (eval_succ_poly a x p) = eval_succ_poly a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [eval_succ_poly, map_sub, map_sum, map_zsmul]

theorem fin4_linear_recurrence_identity {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : eval_succ_poly a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [eval_succ_poly, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end dual_action_pairing

open dual_action_pairing in
theorem plus_endomorphism : dual_action_pairing := by
  intro g l Ω W L φ Λ h_isomorphism _ iso surjective_cover ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have psi_eq_upper_unip : ∀ w, Ψ w = eval_succ_poly a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, eval_succ_poly, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (dual_addMonoidHom W b) = fun p => dual_addMonoidHom Ω (eval_succ_poly a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [psi_eq_upper_unip, block_transform_commutes_hom]
    exact congrArg (fun x => eval_succ_poly a x p) (funext fun k => (hN k b).symm)
  have is_match_at : ∀ y : Bool × Fin 4 → pair_of_rational_vectors (Fin g), ∃ b, eval_succ_poly a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := surjective_cover (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (eval_succ_poly a) (funext hb)).trans (fin4_linear_recurrence_identity a y)⟩
  obtain ⟨P, hP⟩ := ring_automorphism_lifting.K.symmetric_positive_definite_imaginary.lift_equiv_from_images h_isomorphism
  have dense : DenseRange fun y : Bool × Fin 4 → pair_of_rational_vectors (Fin g) => fun p => dual_addMonoidHom Ω (y p) := by
    have hd : DenseRange (dual_addMonoidHom Ω) := by
      have : ⇑(dual_addMonoidHom Ω) = P ∘ replace_form := funext fun b => (congrFun hP (replace_form b)).symm
      rw [this]
      exact P.surjective.denseRange.comp embedding_dense_range_sigma_decomposition_and_lattice P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have surjectivity_alpha : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := is_match_at y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 surjectivity_alpha
  let e := LinearEquiv.ofBijective Ψ ⟨inj, surjectivity_alpha⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have dual_in_lambda : ∀ b ∈ L, dual_addMonoidHom Ω b ∈ Λ := fun b h => by
    rw [← dual_sum_elim_eq_hom]
    exact (hL b).2 h
  have h_dual_rep : ∀ z ∈ Λ, ∃ r ∈ L, z = dual_addMonoidHom Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := dual_range_characterization (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [dual_sum_elim_eq_hom]
    exact h
  have dual : ∀ c, integrality_condition_galois_lattice_torsion L c → integer_symplectic_pairing Ω Λ (dual_addMonoidHom Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (dual_sum_elim_eq_hom Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.affine_transform Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [pairing_sum_decompose, Sum.elim_comp_inl, Sum.elim_comp_inr, pairing_antisymmetric_dual_action_pairing, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.affine_transform Ω l ∈ Λ → ∃ k : ℤ, swap_properties l q = k) →
      integrality_condition_galois_lattice_torsion L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [pairing_sum_decompose, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [pairing_antisymmetric_dual_action_pairing, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := dual_range_characterization hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (dual_addMonoidHom W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨dual_in_lambda _ s.2, dual _ s.1⟩
  · choose r hr scaled_lambda using fun j => h_dual_rep _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.affine_transform Ω q ∧
        ∀ l, Dual.affine_transform Ω l ∈ Λ → ∃ k : ℤ, swap_properties l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := is_match_at fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = dual_addMonoidHom W b := by
      have : z = Ψ (dual_addMonoidHom W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact scaled_lambda j
        · exact (eq' j).trans (dual_sum_decompose Ω (q j))
      rw [this, hT']
    rw [e]
    refine dual_image_in_range ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [eval_succ_poly, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
