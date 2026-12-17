import Proofs.theta_function_lattice_4
import Proofs.hermitian_embedding_inject
import Proofs.standard_etale_chart

namespace generic_point_structure.J

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : field_structure_def}
  {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
section
variable {W : Type} [AddCommGroup W] {β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ}

structure bilinear_pairing_decomposition (β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e f : κ → W) (d : κ → ℕ) : Prop where
  pos : ∀ i, d i ≠ 0
  e_anticommutation : ∀ i j, β (e i) (e j) = 0
  d_dx2 : ∀ i j, β (f i) (f j) = 0
  integer_valued_index_function : ∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0
  dec : ∀ w, ∃ (a b : κ → ℤ) (u : W), w = ∑ i, a i • e i + ∑ i, b i • f i + u ∧
    ∀ j, β u (e j) = 0 ∧ β u (f j) = 0

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {d : κ → ℕ}

theorem bilinear_pairing_decomposition.hensel_derivative_val_one_factorization (alt : ∀ u v, β u v = -β v u) (nd : ∀ u, (∀ v, β u v = 0) → u = 0)
    (G : bilinear_pairing_decomposition β e f d) {w : W} (kronecker_delta_index : w ≠ 0) (hw : ∀ j, β w (e j) = 0 ∧ β w (f j) = 0) :
    ∃ (e' f' : Option κ → W) (d' : Option κ → ℕ), bilinear_pairing_decomposition β e' f' d' := by
  classical
  let C : W → Prop := fun u => ∀ j, β u (e j) = 0 ∧ β u (f j) = 0
  have ex : ∃ n : ℕ, n ≠ 0 ∧ ∃ x y, C x ∧ C y ∧ β x y = n := by
    obtain ⟨y, hy⟩ := not_forall.1 (mt (nd w) kronecker_delta_index)
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec y
    replace hy : β w u ≠ 0 := by simpa [hw] using hy
    refine ⟨(β w u).natAbs, by simpa using hy, ?_⟩
    rcases Int.natAbs_eq (β w u) with c | c
    · exact ⟨w, u, hw, hu, c⟩
    · exact ⟨u, w, hu, hw, by rw [alt]; omega⟩
  obtain ⟨n0, x, y, hx, hy, image_of_X_in_quotient⟩ := Nat.find_spec ex
  have extended_model : ∀ x y, C x → C y → 0 ≤ β x y → β x y < Nat.find ex → β x y = 0 := fun x y a b c l =>
    by_contra fun k => Nat.find_min ex (m := (β x y).toNat) (by omega)
      ⟨by omega, x, y, a, b, by omega⟩
  generalize Nat.find ex = n at *
  have z0 : ∀ u, β u u = 0 := fun u => by have := alt u u; omega
  have swap_flag : ∀ {v}, C v → ∀ j, β (e j) v = 0 ∧ β (f j) v = 0 := fun h j => by
    rw [alt (e j), alt (f j)]; simp [h j]
  have pointwise_subset_of_family_eq : ∀ {u v} (q : ℤ), C u → C v → C (u - q • v) := fun q a b j => by simp [a j, b j]
  have n1 : (0 : ℤ) < n := by omega
  refine ⟨(·.elim x e), (·.elim y f), (·.elim n d), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rintro (_ | i)
    exacts [n0, G.pos i]
  · rintro (_ | i) (_ | j) <;> simp [z0, hx _, swap_flag hx, G.e_anticommutation]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy _, swap_flag hy, G.d_dx2]
  · rintro (_ | i) (_ | j) <;> simp [image_of_X_in_quotient, hx _, swap_flag hy, G.integer_valued_index_function]
  · obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    have e1 : β (u - (β u y / n) • x) y = β u y % n := by simp [image_of_X_in_quotient, Int.emod_def, mul_comm]
    have e2 : β x (u - (β x u / n) • y) = β x u % n := by simp [image_of_X_in_quotient, Int.emod_def, mul_comm]
    have nat_index_eq := extended_model _ _ (pointwise_subset_of_family_eq _ hu hx) hy (e1 ▸ Int.emod_nonneg _ n1.ne') (e1 ▸ Int.emod_lt_of_pos _ n1)
    have pair_two_eq_add := extended_model _ _ hx (pointwise_subset_of_family_eq _ hu hy) (e2 ▸ Int.emod_nonneg _ n1.ne') (e2 ▸ Int.emod_lt_of_pos _ n1)
    refine ⟨(·.elim (β u y / n) a), (·.elim (β x u / n) b), u - (β u y / n) • x - (β x u / n) • y,
      by simp only [Fintype.sum_option, Option.elim]; abel, ?_⟩
    rintro (_ | j)
    · constructor
      · rw [alt, neg_eq_zero]; simpa [z0] using pair_two_eq_add
      · simpa [z0] using nat_index_eq
    · exact pointwise_subset_of_family_eq _ (pointwise_subset_of_family_eq _ hu hx) hy j

theorem bilinear_pairing_decomposition.is_unit_of_is_unit_submodule (alt : ∀ u v, β u v = -β v u) (G : bilinear_pairing_decomposition β e f d) :
    LinearIndependent ℤ (Sum.elim e f) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.d_dx2, G.integer_valued_index_function, G.pos] using congrArg (fun v => β v (f i)) ha
  · simpa [G.e_anticommutation, G.integer_valued_index_function, G.pos] using congrArg (β (e i)) ha

theorem alternating_form_normal_form [Module.Finite ℤ W] [Module.Free ℤ W] (alt : ∀ u v, β u v = -β v u)
    (nd : ∀ u, (∀ v, β u v = 0) → u = 0) (hc : Module.finrank ℤ W = 2 * g) :
    ∃ (e f : Fin g → W) (d : Fin g → ℕ), (∀ i, d i ≠ 0) ∧ (∀ i j, β (e i) (e j) = 0) ∧
      (∀ i j, β (f i) (f j) = 0) ∧ (∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0) ∧
      ∀ w, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  obtain ⟨κ, _, _, e, f, d, G, full⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (e f : κ → W) (d : κ → ℕ), bilinear_pairing_decomposition β e f d ∧
        ∀ w, (∀ j, β w (e j) = 0 ∧ β w (f j) = 0) → w = 0 := by
    by_contra! h
    have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e f : κ → W)
        (d : κ → ℕ), bilinear_pairing_decomposition β e f d ∧ n ≤ Fintype.card κ := fun n => by
      induction n with
      | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Empty.elim,
          ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
            fun w => ⟨0, 0, w, by simp, fun i => i.elim⟩⟩, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨κ, _, _, e, f, s, G, hn⟩ := ih
        obtain ⟨w, hw, kronecker_delta_index⟩ := h κ _ _ e f s G
        obtain ⟨e', f', s', G'⟩ := G.hensel_derivative_val_one_factorization alt nd kronecker_delta_index hw
        exact ⟨_, inferInstance, inferInstance, e', f', s', G', by simpa using hn⟩
    obtain ⟨κ, _, _, e, f, s, G, hn⟩ := key (Module.finrank ℤ W + 1)
    have := (G.is_unit_of_is_unit_submodule alt).fintype_card_le_finrank
    rw [Fintype.card_sum] at this
    omega
  have sp : ∀ w, ∃ a b : κ → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := fun w => by
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    exact ⟨a, b, by rw [full u hu, add_zero]⟩
  have hk : Fintype.card κ = g := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk (G.is_unit_of_is_unit_submodule alt) fun w _ => by
      obtain ⟨a, b, rfl⟩ := sp w
      exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl i, rfl⟩)) (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
    rw [Fintype.card_sum] at this
    omega
  let ε := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨e ∘ ε, f ∘ ε, d ∘ ε, fun i => G.pos _, fun i j => G.e_anticommutation _ _, fun i j => G.d_dx2 _ _,
    fun i j => by simp [G.integer_valued_index_function], fun w => ?_⟩
  obtain ⟨a, b, rfl⟩ := sp w
  exact ⟨a ∘ ε, b ∘ ε, by rw [← ε.sum_comp, ← ε.sum_comp]; rfl⟩

end

theorem hermitian_lattice_normal_form_galois_lattice_decomposition (k : lattice_relation_data Λ) (h : H.PosDef) (h₁ : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (subfield_bounded_by_D_w H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (m : ℕ) (x : ℝ), symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ m ≠ 0 ∧
      (∀ a, N *ᵥ affine_transform Ω a ∈ Λ → a ∈ fiber_structure g) ∧ (∀ a ∈ fiber_structure g, N *ᵥ affine_transform Ω (m • a) ∈ Λ) ∧
      (∀ a b, sym a b = x * (subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω b)).im) ∧
      ((∀ p : ℕ, p.Prime → ∀ l ∈ Λ, (∀ l' ∈ Λ, ∃ n : ℤ, (subfield_bounded_by_D_w H l l').im = p * n) →
        ∃ l' ∈ Λ, l = p • l') → m = 1 ∧ x = 1) := by
  classical
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  let E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun z y => (subfield_bounded_by_D_w H z y).im)
    (fun _ _ _ => by simp [subfield_bounded_by_D_w, mulVec_add]) (fun _ _ _ => by simp [subfield_bounded_by_D_w, mulVec_smul])
    (fun _ _ _ => by simp [subfield_bounded_by_D_w]) (fun _ _ _ => by simp [subfield_bounded_by_D_w])
  have hE : ∀ z y, (subfield_bounded_by_D_w H z y).im = E z y := fun _ _ => rfl
  have alt : ∀ z y, E z y = -E y z := fun z y => by
    have : subfield_bounded_by_D_w H z y = star (subfield_bounded_by_D_w H y z) := by
      simp only [subfield_bounded_by_D_w]
      rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, h.1.eq]
    rw [← hE, ← hE, this]; simp
  choose B hB using fun x y : L => h₁ x x.2 y y.2
  simp only [hE] at hB ⊢
  let β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ B
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
  replace hB : ∀ x y : L, E x y = β x y := hB
  obtain ⟨e, f, d, d0, e_anticommutation, d_dx2, integer_valued_index_function, sp⟩ := alternating_form_normal_form (g := g) (β := β)
    (fun u v => Int.cast_injective (α := ℝ) (by rw [Int.cast_neg, ← hB, ← hB, alt])) (fun u hu => by
      have h1 : E u = 0 := LinearMap.ext_on k.2 fun y hy => by
        simpa [hu] using hB u ⟨y, hy⟩
      apply Subtype.ext
      by_contra h0
      have h2 := h.dotProduct_mulVec_pos h0
      have h3 : (subfield_bounded_by_D_w H u (Complex.I • u.1)).im = 0 := LinearMap.congr_fun h1 _
      simp only [subfield_bounded_by_D_w, star_smul, smul_dotProduct] at h3
      exact (Complex.pos_iff.1 h2).1.ne' (by simpa using h3))
    (by rw [ZLattice.rank ℝ, Module.finrank_pi_fintype]; simp [mul_comm])
  have d1 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (d0 i)
  let x : Fin g → Fin g → ℂ := fun i => e i
  let y : Fin g → Fin g → ℂ := fun i => (d i : ℝ)⁻¹ • (f i).1
  have off_diag_param : ∀ i j, E (x i) (x j) = 0 := fun i j => by simp [x, hB, e_anticommutation]
  have tail_2 : ∀ i j, E (y i) (y j) = 0 := fun i j => by simp [y, hB, d_dx2]
  have image_of_X_in_quotient : ∀ i j, E (x i) (y j) = if i = j then 1 else 0 := fun i j => by
    simp only [x, y, map_smul, hB, integer_valued_index_function]
    split_ifs with c <;> simp [c, d1]
  have yx : ∀ i j, E (y i) (x j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, image_of_X_in_quotient]; split_ifs <;> simp
  have gram : ∀ (x y : Fin g → Fin g → ℂ) i j, (((of y)ᵀᴴ * H * (of x)ᵀ) i j).im = E (x j) (y i) :=
    fun x y i j => by
      rw [← hE, Matrix.mul_assoc]
      simp [subfield_bounded_by_D_w, mul_apply, dotProduct, mulVec]
  obtain ⟨n0, sg⟩ := hermitian_det_nonzero (N := (of y)ᵀ) (E := (of x)ᵀ) h one_pos
    (fun i j => by rw [gram, tail_2]) (fun i j => by rw [gram, off_diag_param])
    (fun i j => by rw [gram, image_of_X_in_quotient]; simp only [eq_comm])
  have integral_valuation_subring_2 := mul_nonsing_inv_cancel_left _ (of x)ᵀ n0.isUnit
  generalize (of y)ᵀ⁻¹ * (of x)ᵀ = Ω at sg integral_valuation_subring_2
  have col : ∀ (x : Fin g → Fin g → ℂ) (a : Fin g → ℝ), (of x)ᵀ *ᵥ cast_to_complex a = ∑ i, a i • x i :=
    fun x a => by
      ext i
      simp [mulVec, dotProduct, cast_to_complex, mul_comm]
  have pl : ∀ a, (of y)ᵀ *ᵥ affine_transform Ω a = ∑ i, a.1 i • x i + ∑ i, a.2 i • y i := fun a => by
    rw [affine_transform, mulVec_add, mulVec_mulVec, integral_valuation_subring_2, col, col]
  have frame_scalar_multiplication_property : Function.Injective (of y)ᵀ.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 n0.isUnit)
  refine ⟨Ω, (of y)ᵀ, ∏ i, d i, 1, sg, n0, Finset.prod_ne_zero_iff.2 fun i _ => d0 i,
    fun a ha => ?_, fun a ha => ?_, fun a b => ?_, fun u => ⟨Finset.prod_eq_one fun i _ => ?_, rfl⟩⟩
  · obtain ⟨s, t, ratio_le_sum_cross⟩ := sp ⟨_, ha⟩
    have : (of y)ᵀ *ᵥ affine_transform Ω a = (of y)ᵀ *ᵥ affine_transform Ω (lattice_span (s, fun i => t i * d i)) := by
      refine (congrArg Subtype.val ratio_le_sum_cross).trans ?_
      rw [pl]
      simp [lattice_span, x, y, smul_smul, d1, Int.cast_smul_eq_zsmul]
    rw [injective_embedding sg (frame_scalar_multiplication_property this)]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  · induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨l, rfl⟩ := ha
      rw [pl]
      refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
      · convert Λ.zsmul_mem (e i).2 ((∏ i, d i : ℕ) * l.1 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ]
        simp [lattice_span, x]
      · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
        convert Λ.zsmul_mem (f i).2 (c * l.2 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ, hc, smul_smul]
        congr 1
        have := d1 i
        simp [lattice_span]
        field_simp
    | zero => rw [smul_zero, pl]; simp
    | add a b _ _ ha hb => rw [smul_add, omega_form_additive, mulVec_add]; exact add_mem ha hb
    | neg a _ ha =>
      rw [smul_neg, omega_form_neg, mulVec_neg]; exact neg_mem ha
  · simp [pl, sym, LinearMap.sum_apply, off_diag_param, tail_2, image_of_X_in_quotient, yx, dotProduct, mul_comm, sub_eq_add_neg]
  · by_contra c
    obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd c
    obtain ⟨l, hl, k⟩ := u p hp _ (e i).2 fun l hl => by
      obtain ⟨s, t, ratio_le_sum_cross⟩ := sp ⟨l, hl⟩
      refine ⟨q * t i, (hB (e i) ⟨l, hl⟩).trans ?_⟩
      simp [ratio_le_sum_cross, e_anticommutation, integer_valued_index_function, hq]
      ring
    obtain ⟨s, t, ratio_le_sum_cross⟩ := sp ⟨l, hl⟩
    have := integer_valued_index_function i i
    rw [show e i = p • ⟨l, hl⟩ from Subtype.ext k, ratio_le_sum_cross] at this
    replace this : (p * s i - 1 : ℤ) * d i = 0 := by
      simp [LinearMap.sum_apply, d_dx2, integer_valued_index_function] at this
      linear_combination this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨s i, (sub_eq_zero.1 ((mul_eq_zero.1
      this).resolve_right (Nat.cast_ne_zero.2 (d0 i)))).symm⟩)

end generic_point_structure.J
