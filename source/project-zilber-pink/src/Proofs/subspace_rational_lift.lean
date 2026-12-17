import Proofs.automorphic_transfer_sets
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.ring_hom_commutes
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Complex
open theta_series_lie_algebra (span_rational_set relation_image_theta_series_lie_algebra ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 irreducible_chain_indices dim codimension_irreducible_component_dimension_3 small_leading_coefficient)

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_toric_image_set : Set A → Prop} {R : A → A → Prop} {N : ℕ} {V W W' : Set A}
theorem greatest_dim_upper_bound (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (irreducible_chain_indices X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.elim fun _ e => e.2.subset.trans fun _ => And.left⟩⟩
theorem strict_subset_increases_dim (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) (hW' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W') (h : W ⊂ W') :
    dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ irreducible_chain_indices X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, greatest_dim_upper_bound hb W⟩
  refine le_csSup ⟨N, greatest_dim_upper_bound hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem codimension_formula (hb : IsGreatest (irreducible_chain_indices X 𝓕 X) N) (h : IsLeast {S | is_toric_image_set S ∧ W ⊆ S} V) :
    codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W = dim X 𝓕 V - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 V) :=
    ⟨⟨V, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ csSup_le' fun _ ⟨c, u, v⟩ =>
      le_csSup ⟨N, greatest_dim_upper_bound hb T⟩ ⟨c, u, fun i => ⟨(v i).1, (v i).2.trans (h.2 ⟨a, b⟩)⟩⟩⟩
  rw [theta_series_lie_algebra.codimension_irreducible_component_dimension_3, this.csInf_eq]
theorem option_sign_int (h : small_leading_coefficient X 𝓕 is_toric_image_set R N) (hV : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V) : {Q | Maximal (fun S => is_toric_image_set S ∧ S ⊆ V) Q}.Finite ∧
    ∀ S, is_toric_image_set S → S ⊆ V → ∃ Q, Maximal (fun S => is_toric_image_set S ∧ S ⊆ V) Q ∧ S ⊆ Q := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine ⟨(h3 V hV).subset fun Q m => ⟨h1 Q m.1.1, m.1.2, fun W a b c => ?_⟩, fun S a b => ?_⟩
  · obtain ⟨T, t⟩ := h2 W a
    have := strict_subset_increases_dim hb a (h1 T t.1.1) (t.1.2.ssubset_of_ne fun e => b.2 (m.2 ⟨e ▸ t.1.1, c⟩ b.1))
    rw [codimension_formula hb t, codimension_formula hb (V := Q) ⟨⟨m.1.1, subset_rfl⟩, fun _ => And.right⟩]
    omega
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (dim X 𝓕 '' {W | (is_toric_image_set W ∧ W ⊆ V) ∧ S ⊆ W}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (greatest_dim_upper_bound hb W)⟩
  obtain ⟨Q, ⟨u, v⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨S, by exact ⟨⟨a, b⟩, subset_rfl⟩⟩) extract_witness_from_existential_bounded_field_degree_framework
  exact ⟨Q, ⟨u, fun T t l => by_contra fun n => absurd (le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨T, ⟨t, v.trans l⟩, rfl⟩)
    (e ▸ not_le.2 (strict_subset_increases_dim hb (h1 Q u.1) (h1 T t.1) ⟨l, n⟩))⟩, v⟩
theorem exists_close_index (o : 1 ∈ 𝓕) (m : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, F * G ∈ 𝓕) (hV : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V) {𝒬 : Set (Set A)} (f : 𝒬.Finite) :
    (∀ Q ∈ 𝒬, ring_like_structure_on_relation X 𝓕 Q ∧ ¬V ⊆ Q) → ∃ F ∈ 𝓕, (∀ Q ∈ 𝒬, ∀ p ∈ Q, F p = 0) ∧ ¬∀ p ∈ V, F p = 0 := by
  have x : V ⊆ X := hV.1.elim fun _ e => e.2.subset.trans fun _ => And.left
  induction 𝒬, f using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨1, o, by simp, fun h => hV.2.1.elim fun p a => one_ne_zero (h p a)⟩
  | insert _ _ ih =>
    intro h
    rw [Set.forall_mem_insert] at h
    obtain ⟨⟨⟨T, t, rfl⟩, n⟩, h⟩ := h
    obtain ⟨F, a, b, c⟩ := ih h
    obtain ⟨G, d, e⟩ : ∃ G ∈ T, ¬∀ p ∈ V, G p = 0 := by_contra fun z => n fun p v => ⟨x v, fun G d =>
      by_contra fun e => z ⟨G, d, fun w => e (w p v)⟩⟩
    refine ⟨F * G, m F a G (t d), Set.forall_mem_insert.2 ⟨fun p v => mul_eq_zero_of_right _ (v.2 G d),
      fun Q u p v => mul_eq_zero_of_left (b Q u p v) _⟩, fun z => ?_⟩
    exact (hV.2.2 _ _ ⟨{F}, Set.singleton_subset_iff.2 a, rfl⟩ ⟨{G}, Set.singleton_subset_iff.2 (t d), rfl⟩ fun p v =>
      (mul_eq_zero.1 (z p v)).imp (fun w => ⟨x v, by simpa⟩) fun w => ⟨x v, by simpa⟩).elim
      (fun w => c fun p v => (w v).2 F rfl) fun w => e fun p v => (w v).2 G rfl
end

theorem rational_span_characterization_subspace_rational_lift {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ span_rational_set ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast ℂ _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Module.Basis.ofVectorSpace ℚ ℂ
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : ℂ) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)

variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ : Fin n → ℂ} {Γ : Subgroup (GL (Fin n) ℤ)}
theorem map_mulVec_rational_matrix (φ : ℂ →ₗ[ℚ] ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℂ) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
section
variable {K : Type} [Field K] [CharZero K] {s v : Fin n → K}
theorem ad_rational_lift (x : Fin n → ℚ) : ad D.L K (bounded_of_le K x) = (ad D.L ℚ x).map Rat.cast := by
  ext; simp [ad, bounded_of_le, Matrix.sum_apply]
theorem basis_elements_in_adjoin_pair {s : Fin n → ℚ} {k : ℕ} (h : s ∈ to_onnf_abbrev D.L D.w ℚ k) : bounded_of_le K s ∈ to_onnf_abbrev D.L D.w K k := funext fun i => by
  simpa [ad_rational_lift, bounded_of_le, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → K) (congrFun h i)
theorem shifted_set (h : s ∈ to_onnf_abbrev D.L D.w K 2) : ad D.L K s * ad D.L K (bounded_of_le K D.w) = 0 ∧
    ad D.L K (bounded_of_le K D.w) * ad D.L K s = (2 : K) • ad D.L K s := by
  have d := congrArg (Rat.castHom K).mapMatrix D.deg
  rw [map_mul, map_mul, map_sub, map_sub, map_one, map_ofNat, map_zero,
    show (Rat.castHom K).mapMatrix (ad D.L ℚ D.w) = _ from (ad_rational_lift D.w).symm] at d
  have e := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (bounded_of_le K D.w) s
  rw [show ad D.L K (bounded_of_le K D.w) *ᵥ s = _ from h, ad_smul_linear_bilinear_symplectic_bounds, Nat.cast_ofNat, eq_sub_iff_add_eq] at e
  generalize ad D.L K (bounded_of_le K D.w) = W at d e
  generalize ad D.L K s = S at e
  have e' : W * S = S * (W + 2) := by rw [← e, two_smul]; noncomm_ring
  have a : S * ((W + 2) * (W + 1) * W) = 0 := by
    rw [← zero_mul S, ← d, mul_assoc _ _ S, show (W - 2) * S = S * W by rw [sub_mul, e']; noncomm_ring, ← mul_assoc _ S,
      mul_assoc _ _ S, show (W - 1) * S = S * (W + 1) by rw [sub_mul, e']; noncomm_ring, ← mul_assoc _ S, e']
    noncomm_ring
  have z : S * W = 0 := (smul_eq_zero_iff_right (show ((24 : ℕ) : K) ≠ 0 by norm_num)).1 (by
    rw [Nat.cast_smul_eq_nsmul, show (24 : ℕ) • (S * W) = S * (W * (W - 1) * (W - 2)) * (2 * W + 6) -
      S * ((W + 2) * (W + 1) * W) * (2 * W - 6) by noncomm_ring, a, d]; simp)
  exact ⟨z, by rw [← e, z, add_zero]⟩
theorem ad_s_annihilates_higher_weight (h : s ∈ to_onnf_abbrev D.L D.w K 2) {k : ℕ} (a : v ∈ to_onnf_abbrev D.L D.w K (k + 1)) : ad D.L K s *ᵥ v = 0 :=
  (smul_eq_zero_iff_right (Nat.cast_ne_zero (R := K).2 k.succ_ne_zero)).1 (by
    rw [← mulVec_smul, ← show ad D.L K (bounded_of_le K D.w) *ᵥ v = _ from a, mulVec_mulVec, (shifted_set h).1, zero_mulVec])
theorem double_ad_s_annihilates (h : s ∈ to_onnf_abbrev D.L D.w K 2) {k : ℕ} (a : v ∈ to_onnf_abbrev D.L D.w K (k + 1)) (x : Fin n → K) :
    ad D.L K s *ᵥ ad D.L K v *ᵥ x = 0 := by
  rw [twisted_discriminant, ad_s_annihilates_higher_weight h a, ad_antisymmetric_simultaneous_diagonalization_lie v, ad_s_annihilates_higher_weight (s := ad D.L K s *ᵥ x) ((mulVec_mulVec _ _ _).trans (by
    rw [(shifted_set h).2, smul_mulVec, Nat.cast_ofNat])) a, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, neg_zero, add_zero]
end
theorem witt_ideal {s : Fin n → ℚ} (m : s ∈ D.u) (z : Fin n → ℚ) : ad D.L ℚ s *ᵥ z ∈ D.u := by
  have h : ad D.L ℚ D.w *ᵥ s = (2 : ℚ) • s := D.low m
  have w : ad D.L ℚ s * ad D.L ℚ D.w = 0 := (shifted_set (D.low m)).1
  have c := fun x (a : ad D.L ℚ D.w *ᵥ x = 0) b => D.exists_commute x (a.trans (by simp)) b s (D.low m)
  by_cases k : D.w ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w = 0
  · rw [(smul_eq_zero_iff_right two_ne_zero).1 (h.symm.trans (c _ (ad_self_zero _) k)), ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _
  obtain ⟨x, x1, c0_prime_bound⟩ : ∃ x, ad D.L ℚ D.w *ᵥ x = 0 ∧ ad D.L ℚ s *ᵥ x = (2 : ℚ) • ad D.L ℚ s *ᵥ z :=
    ⟨((ad D.L ℚ D.w - 1) * (ad D.L ℚ D.w - 2)) *ᵥ z, by rw [mulVec_mulVec, ← mul_assoc, D.deg, zero_mulVec], by
      rw [mulVec_mulVec, ← mul_assoc, mul_sub _ _ 1, w, zero_sub, mul_one, neg_mul, mul_sub, w, zero_sub, neg_neg, mul_two,
        add_mulVec, two_smul]⟩
  have := c (x - (x ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w / D.w ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w) • D.w) (by
    rw [mulVec_sub, mulVec_smul, x1, ad_self_zero, smul_zero, sub_zero]) (by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ k, sub_self])
  rw [ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, smul_mulVec, h, ad_antisymmetric_simultaneous_diagonalization_lie, c0_prime_bound, sub_eq_zero] at this
  exact (D.u.smul_mem_iff two_ne_zero).1 (neg_mem_iff.1 (this ▸ D.u.smul_mem _ (D.u.smul_mem _ m)))
theorem transpose_2 (h : μ ∈ affine_set D μ₀) {s : Fin n → ℂ} (m : s ∈ span_rational_set ℂ (D.u : Set (Fin n → ℚ))) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, add_right_inj]
  refine (Submodule.span_le (p := LinearMap.eqLocus (-(ad D.L ℂ μ).mulVecLin) LinearMap.id)).2 ?_ m
  rintro _ ⟨s, m, rfl⟩
  refine (ad_antisymmetric_simultaneous_diagonalization_lie (bounded_of_le ℂ s) μ).symm.trans ?_
  obtain ⟨J, v, t, j, a, b, rfl⟩ := connectedComponentIn_subset _ _ h
  have q := basis_elements_in_adjoin_pair (K := ℂ) (D.low m)
  have c : ∀ x : Fin n → ℚ, unit_conjugate (bounded_of_le ℝ x) = bounded_of_le ℂ x := fun x => funext fun _ => ofReal_ratCast _
  have a' : unit_conjugate v ∈ to_onnf_abbrev D.L D.w ℂ (0 + 1) := by
    change _ = _
    rw [← c, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, show ad D.L ℝ (bounded_of_le ℝ D.w) *ᵥ v = _ from a]; simp
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (unit_conjugate v) * (1 + (2 : ℂ)⁻¹ • ad D.L ℂ (unit_conjugate v)) := by
    rw [ad_complex_lifts_real, mul_add, mul_one, mul_smul_comm, pow_two, add_assoc]
    ext i k; simp [mul_apply, one_apply, apply_ite ofReal]
  rw [e, ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, double_ad_s_annihilates q (k := 1) b, add_zero, add_mulVec, one_mulVec, mulVec_add,
    ← mulVec_mulVec, double_ad_s_annihilates q a', add_zero, show (fun i => -I * J i - D.w i / 2) = -I • unit_conjugate J - (2 : ℂ)⁻¹ • bounded_of_le ℂ D.w from
      funext fun i => by simp [unit_conjugate, bounded_of_le, div_eq_inv_mul], mulVec_sub, mulVec_smul, mulVec_smul, ad_antisymmetric_simultaneous_diagonalization_lie _ (bounded_of_le ℂ D.w),
    show ad D.L ℂ (bounded_of_le ℂ D.w) *ᵥ bounded_of_le ℂ s = _ from q, ad_antisymmetric_simultaneous_diagonalization_lie, ad_complex_lifts_real, ← c s, ← mat_vec_mul_commutes_real_embedding, j.2.2.2 _ (basis_elements_in_adjoin_pair (D.low m)), c]
  ext i; simp [unit_conjugate, bounded_of_le]
theorem zeta_norm_bounds (p : Fin n → ℂ) : Eqv D Γ p p := ⟨1, one_mem _, 0, zero_mem _, by simp [ad_zero_simultaneous_diagonalization_lie]⟩

theorem pointwise_special_singleton_equivalence : pointwise_special_and_singleton := fun n D μ₀ _ Γ a _ => by
  obtain ⟨r, hr⟩ : ∃ r : (Fin n → ℚ) →ₗ[ℚ] Fin n ⊕ Fin n → ℚ, ∀ x, r x = Sum.elim (fun _ => 0) x :=
    ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ LinearMap.inr ℚ _ _, fun x => funext fun i => by
      cases i <;> rfl⟩
  constructor
  · rintro _ ⟨G, g, u, e, rfl⟩
    obtain ⟨_, μ, ⟨m, p⟩, -⟩ := e
    have k : ∀ x ∈ G, ∀ y ∈ G.comap r, ad D.L ℚ (x ∘ .inr) *ᵥ y ∈ G.comap r := fun x b y c => by
      have := g x b _ c
      rw [hr, Sum.elim_comp_inl, Sum.elim_comp_inr, show ad D.L ℚ _ *ᵥ (fun _ => 0) = fun _ => 0 from mulVec_zero _, ← hr] at this
      exact this
    refine ⟨G.comap r, μ, m, fun x b y c => by simpa only [hr, Sum.elim_comp_inr] using k _ b y c,
      fun s b => (congrArg (· ∈ G) (hr s)).mpr (u s b).2, fun x b => rational_span_characterization_subspace_rational_lift.2 fun φ => ?_, congrArg _ (Set.ext fun ν =>
        and_congr_right fun _ => ?_)⟩
    · rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_rational_lift, ← mulVec_neg, map_mulVec_rational_matrix, show φ ∘ (-μ) = -(φ ∘ μ) from funext fun _ => map_neg φ _, mulVec_neg, ← ad_antisymmetric_simultaneous_diagonalization_lie]
      exact k _ (rational_span_characterization_subspace_rational_lift.1 p φ) x b
    rw [← Submodule.sub_mem_iff_left _ p, rational_span_characterization_subspace_rational_lift, rational_span_characterization_subspace_rational_lift]
    exact forall_congr' fun φ => (congrArg (· ∈ G) ((hr _).trans (funext fun i => by cases i <;> simp))).to_iff.symm
  rintro p ⟨m, U, f, u, ⟨-, c⟩, b, triple_y_one_one_y_inv, e⟩
  obtain ⟨G, g⟩ : ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ), ∀ x, x ∈ G ↔ x ∘ .inl ∈ U ∧ x ∘ .inr - f *ᵥ x ∘ .inl ∈ D.u :=
    ⟨U.comap (LinearMap.funLeft ℚ ℚ .inl) ⊓ D.u.comap (LinearMap.funLeft ℚ ℚ .inr - f.mulVecLin ∘ₗ LinearMap.funLeft ℚ ℚ .inl),
      fun _ => Iff.rfl⟩
  have k : ∀ μ, Sum.elim a μ ∈ span_rational_set ℂ (G : Set (Fin n ⊕ Fin n → ℚ)) ↔ μ - p ∈ span_rational_set ℂ (D.u : Set (Fin n → ℚ)) := fun μ => by
    rw [← Submodule.add_mem_iff_left _ e, sub_add_sub_cancel, rational_span_characterization_subspace_rational_lift, rational_span_characterization_subspace_rational_lift]
    refine forall_congr' fun φ => (g _).trans ((and_iff_right (rational_span_characterization_subspace_rational_lift.1 c φ)).trans (congrArg (· ∈ D.u) ?_).to_iff)
    exact (congrArg (φ ∘ μ - ·) (map_mulVec_rational_matrix φ f a).symm).trans (funext fun _ => (map_sub φ _ _).symm)
  refine ⟨G, fun x h y h' => (g _).2 ?_, fun s h => ⟨(g _).2 ⟨u h, sub_mem (zero_mem _) (triple_y_one_one_y_inv s h)⟩,
    (g _).2 ⟨zero_mem _, sub_mem h (triple_y_one_one_y_inv _ (zero_mem _))⟩⟩, ⟨p, p, rfl, zeta_norm_bounds p⟩, Set.ext fun q => ⟨?_, ?_⟩⟩
  · rw [g] at h h'
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine ⟨(b _ h.1 _ h'.1).1, ?_⟩
    convert sub_mem (sub_mem (witt_ideal h.2 (y ∘ .inr)) (witt_ideal h'.2 (f *ᵥ x ∘ .inl))) (b _ h.1 _ h'.1).2 using 1
    rw [ad_antisymmetric_simultaneous_diagonalization_lie (_ - _) (f *ᵥ _), ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub]; abel
  · rintro ⟨_, rfl, h⟩
    exact ⟨_, ⟨m, (k _).2 (by rw [sub_self]; exact zero_mem _)⟩, h⟩
  rintro ⟨μ, ⟨h, h'⟩, γ, t, s, v, rfl⟩
  have w := add_mem ((k μ).1 h') v
  exact ⟨p, rfl, γ, t, _, w, by rw [← mulVec_mulVec, ← mulVec_mulVec, transpose_2 h v, transpose_2 m w, ← add_assoc, add_sub_cancel]⟩

theorem one_in : 1 ∈ eval_family_on_support D μ₀ Γ := ⟨0, {0}, fun _ _ => 1, by
  simp only [Finset.mem_singleton, forall_eq, implies_true, and_true]
  exact ⟨analyticOn_const, by simp, by simp, by simp [theta_series_lie_algebra.exp_decay_factor, bounded_of_le, dotProduct], fun _ _ _ => ⟨1, by simp⟩⟩, by simp⟩
theorem mul_closed_in_set : ∀ F ∈ eval_family_on_support D μ₀ Γ, ∀ G ∈ eval_family_on_support D μ₀ Γ, F * G ∈ eval_family_on_support D μ₀ Γ := by
  classical
  rintro F ⟨k, s, f, f1, f2⟩ G ⟨l, t, g, g1, g2⟩
  refine ⟨k + l, (s ×ˢ t).image fun p => p.1 + p.2, fun χ B => ∑ p ∈ s ×ˢ t with p.1 + p.2 = χ, f p.1 B * g p.2 B,
    fun χ m => ⟨?_, ?_⟩, fun μ B h => ?_⟩
  · have q : ∀ p ∈ (s ×ˢ t).filter fun p => p.1 + p.2 = χ, modular_form_structure D μ₀ Γ k p.1 (f p.1) ∧ modular_form_structure D μ₀ Γ l p.2 (g p.2) ∧
        p.1 + p.2 = χ := fun p m => by
      rw [Finset.mem_filter, Finset.mem_product] at m
      exact ⟨(f1 _ m.1.1).1, (g1 _ m.1.2).1, m.2⟩
    beta_reduce
    generalize (s ×ˢ t).filter (fun p => p.1 + p.2 = χ) = T at q ⊢
    refine ⟨T.analyticOn_fun_sum fun p m => (q p m).1.holo.mul (q p m).2.1.holo, fun μ B h a b => ?_,
      fun γ a μ B h => Finset.sum_congr rfl fun p m => by rw [(q p m).1.inv γ a μ B h, (q p m).2.1.inv γ a μ B h],
      fun z a μ B h => ?_, fun μ B h => ?_⟩
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p m => by
        rw [pow_add, mul_mul_mul_comm, (q p m).1.wt μ B h a b, (q p m).2.1.wt μ B h a b]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p m => by
        rw [(q p m).1.index z a μ B h, (q p m).2.1.index z a μ B h, mul_mul_mul_comm, ← (q p m).2.2,
          show bounded_of_le ℂ (p.1 + p.2) = bounded_of_le ℂ p.1 + bounded_of_le ℂ p.2 from funext fun _ => Rat.cast_add _ _, add_dotProduct]
        simp only [theta_series_lie_algebra.exp_decay_factor, mul_add, exp_add]
    choose! C hC using fun p m => (q p m).1.bdd μ B h
    choose! C' hC' using fun p m => (q p m).2.1.bdd μ B h
    exact ⟨∑ p ∈ T, C p * C' p, fun a u => norm_sum_le_of_le _ fun p m => norm_mul_le_of_le (hC p m a u) (hC' p m a u)⟩
  · obtain ⟨p, a, rfl⟩ := Finset.mem_image.1 m
    refine Finset.forall_mem_image.2 fun q b x c => ?_
    rw [Finset.mem_product] at a b
    rw [add_dotProduct, add_dotProduct, (f1 _ a.1).2 _ b.1 x c, (g1 _ a.2).2 _ b.2 x c]
  rw [Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem _, Finset.sum_product' (f := fun a b => f a B * g b B),
    ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, f2 μ B h, g2 μ B h]

theorem matrix_block_embedding : combined_implications := ⟨fun z n D μ₀ Γ a b _ => option_sign_int (z n D μ₀ Γ a b), fun t z n D μ₀ Γ a b V μ v d => by
  obtain ⟨_, -, -, _, _, -, ⟨m, -⟩, -⟩ : (V ∩ image_set_under_morphism D μ₀ μ).Nonempty := by_contra fun e =>
    v.2.1.elim fun p c => one_ne_zero (d 1 one_in (fun p c => (e ⟨p, c⟩).elim) p c)
  have z := z n D μ₀ Γ a b μ m
  have t := t n D μ₀ a Γ μ m
  obtain ⟨f, k⟩ := option_sign_int z v
  by_contra e
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := exists_close_index one_in mul_closed_in_set v f fun Q q =>
    ⟨(z.1.2.2.1 Q q.1.1).1, fun l => e (t.1 V (l.antisymm q.1.2 ▸ q.1.1))⟩
  refine l_fixes_vector_c (d F f1 fun p c => ?_)
  obtain ⟨Q, q, l⟩ := k _ (t.2 p c.2) fun q ⟨_, u, w⟩ => (z.1.2.1 V v.1).subset ⟨_, u ▸ c.1, w⟩
  exact f2 Q q p (l ⟨p, rfl, zeta_norm_bounds p⟩)⟩

end automorphic_transfer_framework.ring_hom_commutes
