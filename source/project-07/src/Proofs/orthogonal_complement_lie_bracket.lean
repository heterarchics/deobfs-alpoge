module
public import Proofs.determinant_inequality_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def linear_form_from_tuple (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem single_minus_smul_single_sum [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem nonvanishing_single_implies_ker_lt_card [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def orthogonal_complement_in_submodule {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu boolean_component_weight := ⟨H.add_mem hu.1 boolean_component_weight.1, fun x hx => by simp [hu.2 x hx, boolean_component_weight.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem orthogonal_complement_in_submodule_mem_iff {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ orthogonal_complement_in_submodule H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem orthogonal_complement_le_submodule {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    orthogonal_complement_in_submodule H B ≤ H := fun _ hu => hu.1

theorem span_of_basis_eq_submodule {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem lie_bracket_log_derivative_identity (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem lie_bracket_wronskian_identity (f g : ι → K) (v h : Derivation ℚ K K) :
    log_deriv_pairing f g ⁅v, h⁆ = v (log_deriv_pairing f g h) - h (log_deriv_pairing f g v) + commutator_pairing f g v h := by
  simp only [log_deriv_pairing, commutator_pairing]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => lie_bracket_log_derivative_identity (f i) (g i) v h

def log_derivative_map (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def apply_derivations_map (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def composed_pairing_map (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := linear_form_from_tuple g ∘ₗ log_derivative_map f

theorem composed_pairing_eq_wronskian (f g : ι → K) (v : Derivation ℚ K K) : composed_pairing_map f g v = log_deriv_pairing f g v := rfl

def bilinear_wronskian_form (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (commutator_pairing f g)
    (fun v w h => by
      simp only [commutator_pairing, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [commutator_pairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [commutator_pairing, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [commutator_pairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem symm_lie_bracket_wronskian (f g : ι → K) (v h : Derivation ℚ K K) :
    bilinear_wronskian_form f g v h = commutator_pairing f g v h := rfl

theorem antisymm_lie_bracket_wronskian (f g : ι → K) (v h : Derivation ℚ K K) : bilinear_wronskian_form f g h v = -bilinear_wronskian_form f g v h := by
  simp only [symm_lie_bracket_wronskian, commutator_pairing, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def kernel_submodule_lie_bracket_wronskian (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (composed_pairing_map f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem mem_kernel_submodule_iff {x : Derivation ℚ K K} : x ∈ kernel_submodule_lie_bracket_wronskian W f g ↔ x ∈ W ∧ log_deriv_pairing f g x = 0 := by
  simp [kernel_submodule_lie_bracket_wronskian, Submodule.mem_inf, LinearMap.mem_ker, composed_pairing_eq_wronskian]

theorem bracket_eval_on_kernel (bracket : commutator_log_deriv_identity) {x y : Derivation ℚ K K} (hx : x ∈ kernel_submodule_lie_bracket_wronskian W f g)
    (hy : y ∈ kernel_submodule_lie_bracket_wronskian W f g) : log_deriv_pairing f g ⁅x, y⁆ = bilinear_wronskian_form f g x y :=
  bracket K ι f g x y (mem_kernel_submodule_iff.1 hx).2 (mem_kernel_submodule_iff.1 hy).2

theorem bracket_closes_on_kernel (bracket : commutator_log_deriv_identity) (hW : lie_subalgebra_adelic_transcendence_setup W) {x y : Derivation ℚ K K}
    (hx : x ∈ kernel_submodule_lie_bracket_wronskian W f g) (hy : y ∈ kernel_submodule_lie_bracket_wronskian W f g) (hxy : bilinear_wronskian_form f g x y = 0) :
    ⁅x, y⁆ ∈ kernel_submodule_lie_bracket_wronskian W f g :=
  mem_kernel_submodule_iff.2 ⟨hW x (mem_kernel_submodule_iff.1 hx).1 y (mem_kernel_submodule_iff.1 hy).1,
    by rw [bracket_eval_on_kernel bracket hx hy, hxy]⟩

theorem quotient_is_lie_ideal (bracket : commutator_log_deriv_identity) (hW : lie_subalgebra_adelic_transcendence_setup W) :
    lie_subalgebra_adelic_transcendence_setup (orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g)) := by
  intro u hu x hx
  rw [orthogonal_complement_in_submodule_mem_iff] at hu hx ⊢
  have h_tendsto_sum := bracket_closes_on_kernel bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨h_tendsto_sum, fun y hy => ?_⟩
  have hxy := bracket_closes_on_kernel bracket hW hx.1 hy (hx.2 y hy)
  have huy := bracket_closes_on_kernel bracket hW hu.1 hy (hu.2 y hy)
  rw [← bracket_eval_on_kernel bracket h_tendsto_sum hy, lie_lie, ← composed_pairing_eq_wronskian, map_sub, composed_pairing_eq_wronskian,
    composed_pairing_eq_wronskian, bracket_eval_on_kernel bracket hu.1 hxy, bracket_eval_on_kernel bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem radical_annihilates_g {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, h_t_sub, boolean_component_weight⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have h_bounded_growth : v ∈ kernel_submodule_lie_bracket_wronskian W f g := mem_kernel_submodule_iff.2 ⟨h_t_sub, by
    simp only [log_deriv_pairing, boolean_component_weight, single_minus_smul_single_sum, hi₀, mul_one, sub_self]⟩
  have h := (orthogonal_complement_in_submodule_mem_iff.1 hu).2 v h_bounded_growth
  rw [symm_lie_bracket_wronskian, commutator_pairing] at h
  simp only [hdu, boolean_component_weight, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, single_minus_smul_single_sum, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem radical_finite_dim_bound {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g)) ∧
      finrank K (orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g)) < Fintype.card ι := by
  classical
  let R := orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g)
  let S := LinearMap.ker (linear_form_from_tuple g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (log_derivative_map f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (mem_kernel_submodule_iff.1 (orthogonal_complement_in_submodule_mem_iff.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : log_derivative_map f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (mem_kernel_submodule_iff.1 (orthogonal_complement_in_submodule_mem_iff.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, radical_annihilates_g hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (nonvanishing_single_implies_ker_lt_card i₀ (by simp [linear_form_from_tuple, Pi.single_apply, hi₀]))⟩

theorem submodule_dim_bound {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ kernel_submodule_lie_bracket_wronskian W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (linear_form_from_tuple g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (log_derivative_map f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (mem_kernel_submodule_iff.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (apply_derivations_map g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [apply_derivations_map, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : log_derivative_map f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : apply_derivations_map g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (mem_kernel_submodule_iff.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := nonvanishing_single_implies_ker_lt_card (φ := linear_form_from_tuple g) i₀ (by simp [linear_form_from_tuple, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := nonvanishing_single_implies_ker_lt_card (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem complement_det_nonzero (bracket : commutator_log_deriv_identity) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ kernel_submodule_lie_bracket_wronskian W f g)
    (hdisj : Disjoint (orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g)) C)
    (hsup : kernel_submodule_lie_bracket_wronskian W f g ≤ orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (h_deformation : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => log_deriv_pairing f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => h_deformation ▸ Submodule.subset_span (Set.mem_range_self a)
  intro det_bound_divisibility
  obtain ⟨z, hz, house_bound_z⟩ := Matrix.exists_vecMul_eq_zero_iff.2 det_bound_divisibility
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', bilinear_wronskian_form f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * log_deriv_pairing f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun house_bound_z a'
    calc bilinear_wronskian_form f g (∑ a, z a • h a) (h a') = ∑ a, z a * bilinear_wronskian_form f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * log_deriv_pairing f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [bracket_eval_on_kernel bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have h_ker_bound : C ≤ LinearMap.ker (bilinear_wronskian_form f g (∑ a, z a • h a)) :=
    h_deformation ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f g) (bilinear_wronskian_form f g) := by
    refine orthogonal_complement_in_submodule_mem_iff.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, antisymm_lie_bracket_wronskian f g r, (orthogonal_complement_in_submodule_mem_iff.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (h_ker_bound hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.System

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.System

theorem bracket_instance_exists : commutator_log_deriv_identity := by
  intro K ι _ _ _ f g v h boolean_component_weight hh
  rw [lie_bracket_wronskian_identity, boolean_component_weight, hh, map_zero, map_zero, sub_zero, zero_add]

theorem implies_prop_instance_exists : implies_prop := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨h_top_val_bound, h_radical_dim_bound⟩ := radical_finite_dim_bound hi₀ hsurj hinj
  set H := kernel_submodule_lie_bracket_wronskian W f g
  set R := orthogonal_complement_in_submodule H (bilinear_wronskian_form f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have h_charpoly_eval : C ≤ H := Submodule.map_subtype_le H q
  have h_poly_identity : R ≤ H := orthogonal_complement_le_submodule H _
  have le_of_kernel : H ≤ W := fun x hx => (mem_kernel_submodule_iff.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, fr_implies_property, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR fr_implies_property
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨dim_bound_result, h_submodule_dim⟩ := submodule_dim_bound hi₀ hinj h_charpoly_eval
  obtain ⟨e, euler_eval_in_span, he⟩ := hsurj (Pi.single i₀ 1)
  have log_deriv_eq_one : log_deriv_pairing f g e = 1 := by
    simp only [log_deriv_pairing, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [log_deriv_pairing] at log_deriv_eq_one
  let h_block_diag_support := Module.finBasis K R
  let base_parameter_b := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => h_block_diag_support a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => base_parameter_b a
  have hu : Submodule.span K (Set.range u) = R := span_of_basis_eq_submodule h_block_diag_support
  have hw : Submodule.span K (Set.range w) = C := span_of_basis_eq_submodule base_parameter_b
  have aeval_in_ring : ∀ a, u a ∈ R := fun a => (h_block_diag_support a).2
  have h_is_algebraic_3 : ∀ a, w a ∈ C := fun a => (base_parameter_b a).2
  have h_sum_elim_mem : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [h_poly_identity (aeval_in_ring a), h_charpoly_eval (h_is_algebraic_3 a)]
  have h_lin_indep : LinearIndependent K u := h_block_diag_support.linearIndependent.map' R.subtype R.ker_subtype
  have h_linear_indep : LinearIndependent K w := base_parameter_b.linearIndependent.map' C.subtype C.ker_subtype
  have h_span_eq_sup : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have disjoint_span_submodule : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (mem_kernel_submodule_iff.1 (sup_le h_poly_identity h_charpoly_eval hx)).2
    rw [← composed_pairing_eq_wronskian, map_smul, composed_pairing_eq_wronskian, log_deriv_eq_one, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, h_radical_dim_bound, h_submodule_dim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h_lin_indep.sum_type h_linear_indep (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [h_span_eq_sup, Set.range_const]
    exact disjoint_span_submodule
  · rw [Set.Sum.elim_range, Submodule.span_union, h_span_eq_sup, Set.range_const]
    refine le_antisymm (sup_le (sup_le (h_poly_identity.trans le_of_kernel) (h_charpoly_eval.trans le_of_kernel))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 euler_eval_in_span))) fun x hx => ?_
    have hxH : x - log_deriv_pairing f g x • e ∈ H := mem_kernel_submodule_iff.2 ⟨W.sub_mem hx (W.smul_mem _ euler_eval_in_span), by
      rw [← composed_pairing_eq_wronskian, map_sub, map_smul, composed_pairing_eq_wronskian, composed_pairing_eq_wronskian, log_deriv_eq_one, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨log_deriv_pairing f g x, rfl⟩ : log_deriv_pairing f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show lie_subalgebra_adelic_transcendence_setup (Submodule.span K (Set.range u))
    rw [hu]
    exact quotient_is_lie_ideal bracket hW
  · intro x
    exact (mem_kernel_submodule_iff.1 (h_sum_elim_mem x)).2
  · show log_deriv_pairing f g e ≠ 0
    rw [log_deriv_eq_one]
    exact one_ne_zero
  · intro a x
    exact (bracket_eval_on_kernel bracket (h_poly_identity (aeval_in_ring a)) (h_sum_elim_mem x)).trans ((orthogonal_complement_in_submodule_mem_iff.1 (aeval_in_ring a)).2 _ (h_sum_elim_mem x))
  · exact complement_det_nonzero bracket h_charpoly_eval hdisj hsup h_linear_indep hw

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
