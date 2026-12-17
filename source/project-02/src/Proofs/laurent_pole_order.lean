import Proofs.subalgebra_extension_existence
import Proofs.hahn_series_base_change_3

noncomputable section

open scoped LaurentSeries TensorProduct

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.laurent_pole_base_change
open integral_covering_and_lifting integral_covering_and_lifting.BaseChange

variable {F : Type} [Field F]

theorem hahn_series_order_eq_eventual_arithmetic_properties {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem nonzero_and_order_of_pole {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : leading_term_at_k k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (hahn_series_order_eq_eventual_arithmetic_properties h1 h.2).1⟩

theorem pole_preserved_under_map (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : leading_term_at_k k y) :
    leading_term_at_k k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem order_of_linear_combination_of_poles {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk kernel_nonzero
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have ideal_restriction_norm_bound : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have kernel_nonzero : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := hahn_series_order_eq_eventual_arithmetic_properties (htop ▸ kernel_nonzero) ideal_restriction_norm_bound
  exact ⟨h1, h2.trans htop⟩

theorem linear_indep_on_pole_elements {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra kernel_nonzero
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 kernel_nonzero
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (order_of_linear_combination_of_poles b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem algebra_map_mul_eq_smul {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem algebra_map_laurant_eq_smul_one {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← algebra_map_mul_eq_smul, mul_one]

theorem smul_eq_algebraMap_mul {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [algebra_map_mul_eq_smul, Algebra.algebraMap_self, RingHom.id_apply]

theorem smul_mem_subalgebra {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [algebra_map_mul_eq_smul, Algebra.algebraMap_self, RingHom.id_apply] at this

def has_element_of_pole_order (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def normalized_pole_element (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : has_element_of_pole_order A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem normalized_pole_element_mem (A : Subalgebra F F⸨X⸩) (k : ℕ) : normalized_pole_element A k ∈ A := by
  unfold normalized_pole_element
  split_ifs with h
  · exact smul_mem_subalgebra _ h.choose_spec.1
  · exact zero_mem _

theorem normalized_pole_element_has_pole {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : has_element_of_pole_order A k) :
    leading_term_at_k k (normalized_pole_element A k) := by
  obtain ⟨-, kernel_nonzero, add_order_eq_n⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, add_order_eq_n]
  have lead_coeff_ne_zero : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 kernel_nonzero
  simp only [normalized_pole_element, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ lead_coeff_ne_zero]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [add_order_eq_n]; exact hn), smul_zero]

theorem mem_span_of_basis_elements {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (normalized_pole_element A '' {k | has_element_of_pole_order A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (normalized_pole_element A '' {k | has_element_of_pole_order A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have add_order_eq_n : x.order = -N := by omega
  have hP : has_element_of_pole_order A N := ⟨x, hx, hx0, add_order_eq_n⟩
  obtain ⟨hm1, exponential_inverse_for_level_two⟩ := normalized_pole_element_has_pole hP
  have hy : x - x.leadingCoeff • normalized_pole_element A N ∈ A :=
    sub_mem hx (smul_mem_subalgebra _ (normalized_pole_element_mem A N))
  have hmem : x.leadingCoeff • normalized_pole_element A N ∈ Submodule.span F (normalized_pole_element A '' {k | has_element_of_pole_order A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices unique_derivation_implies_homogeneous_irreducibility : x - x.leadingCoeff • normalized_pole_element A N ∈
      Submodule.span F (normalized_pole_element A '' {k | has_element_of_pole_order A k}) by
    simpa using add_mem unique_derivation_implies_homogeneous_irreducibility hmem
  set y := x - x.leadingCoeff • normalized_pole_element A N with h_y_def_2
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have h_deg : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [h_y_def_2, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (add_order_eq_n ▸ h), exponential_inverse_for_level_two n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, add_order_eq_n, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (h_deg _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem map_mem_base_change (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ cast_succ_2 A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem base_change_mem_span_image (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ cast_succ_2 A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← hahn_series_map_ring_hom_apply_base_change_3, ← hahn_series_map_ring_hom_apply_base_change_3, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ c hy
  have h_bound_117 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [algebra_map_laurant_eq_smul_one, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← hahn_series_map_ring_hom_apply_base_change_3, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact h_bound_117 y hy x hx

theorem base_change_mem_span_basis (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ cast_succ_2 A E) :
    f ∈ Submodule.span E ((fun k => (normalized_pole_element A k).map (algebraMap F E)) '' {k | has_element_of_pole_order A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (base_change_mem_span_image E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := map_preserves_span_valuation_power_approximation (algebraMap F E) (mem_span_of_basis_elements hA ha)
  rwa [Set.image_image] at this

theorem order_witnessed_in_subalgebra (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ cast_succ_2 A E) (rational_in_zmultiples_implies_zero : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (base_change_mem_span_basis E hA hf)
  have kernel_nonzero : l ≠ 0 := by rintro rfl; exact rational_in_zmultiples_implies_zero (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 kernel_nonzero
  have hb : ∀ k ∈ l.support, (normalized_pole_element A k).map (algebraMap F E) ≠ 0 ∧
      ((normalized_pole_element A k).map (algebraMap F E)).order = -k := fun k hk =>
    nonzero_and_order_of_pole (pole_preserved_under_map E (normalized_pole_element_has_pole (hl hk)))
  have h := (order_of_linear_combination_of_poles _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := nonzero_and_order_of_pole (normalized_pole_element_has_pole (hl (l.support.max'_mem hs)))
  exact ⟨_, normalized_pole_element_mem A _, hm.1, hm.2.trans h.symm⟩

theorem lift_coefficient_prescription (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ leading_term_at_k k (e k)) ∧
      ∀ f ∈ cast_succ_2 A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | has_element_of_pole_order A k}, normalized_pole_element A, fun k hk => ⟨normalized_pole_element_mem A k, normalized_pole_element_has_pole hk⟩,
    fun _ hf => base_change_mem_span_basis E hA hf⟩

def hahn_series_algebra_map_hahn_series_finite_place_transfer (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { hahn_series_map_ring_hom_hahn_series_linear_maps (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [algebra_map_laurant_eq_smul_one, algebra_map_laurant_eq_smul_one, hahn_series_map_smul_base_change_3, Algebra.algebraMap_self,
        RingHom.id_apply, ← hahn_series_map_ring_hom_apply_base_change_3, map_one] }

theorem scalar_tower_F_E_power_series (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [algebra_map_laurant_eq_smul_one (L := L) c, algebra_map_laurant_eq_smul_one (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def tensor_product_to_base_change (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := scalar_tower_F_E_power_series (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((hahn_series_algebra_map_hahn_series_finite_place_transfer E).comp A.val) fun _ _ => Commute.all _ _

theorem tensor_product_map_simple_tensor (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    tensor_product_to_base_change A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := scalar_tower_F_E_power_series (F := F) E E
  rw [tensor_product_to_base_change, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [algebra_map_mul_eq_smul, Algebra.algebraMap_self, RingHom.id_apply]

theorem range_eq_base_change (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (tensor_product_to_base_change A E).range = cast_succ_2 A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change tensor_product_to_base_change A E x ∈ cast_succ_2 A E
    induction x with
    | tmul c a =>
      rw [tensor_product_map_simple_tensor, smul_eq_algebraMap_mul]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (map_mem_base_change E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change tensor_product_to_base_change A E _ = _; rw [tensor_product_map_simple_tensor, one_smul]⟩

theorem scalar_mul_coe_subalgebra {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebra_map_mul_eq_smul, Algebra.algebraMap_self, RingHom.id_apply]

def basis_elements_as_subalgebra (A : Subalgebra F F⸨X⸩) : {k // has_element_of_pole_order A k} → A :=
  fun k => ⟨normalized_pole_element A k, normalized_pole_element_mem A k⟩

theorem basis_elements_linear_independent_laurent_pole_base_change (A : Subalgebra F F⸨X⸩) : LinearIndependent F (basis_elements_as_subalgebra A) := by
  have hli : LinearIndepOn F (normalized_pole_element A) {k | has_element_of_pole_order A k} :=
    linear_indep_on_pole_elements _ _ fun k hk => nonzero_and_order_of_pole (normalized_pole_element_has_pole hk)
  intro l l' h
  apply hli
  have complex_sign_to_zmod2 : ∀ m : {k // has_element_of_pole_order A k} →₀ F, ((Finsupp.linearCombination F (basis_elements_as_subalgebra A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // has_element_of_pole_order A k} => normalized_pole_element A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [scalar_mul_coe_subalgebra]
    rfl
  exact (complex_sign_to_zmod2 l).symm.trans ((congrArg Subtype.val h).trans (complex_sign_to_zmod2 l'))

theorem span_of_basis_is_top_laurent_pole_base_change {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (basis_elements_as_subalgebra A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (normalized_pole_element A '' {k | has_element_of_pole_order A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (basis_elements_as_subalgebra A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨normalized_pole_element_mem A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨coordinate_satisfies_H, hz2⟩ := hz
      exact ⟨add_mem hy1 coordinate_satisfies_H, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨smul_mem_subalgebra c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (scalar_mul_coe_subalgebra c ⟨y, hy1⟩).symm
  exact (key x (mem_span_of_basis_elements hA hx)).2

theorem tensor_product_map_injective_laurent_pole_base_change {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (tensor_product_to_base_change A E) := by
  set A_j_is_valid_bound := Module.Basis.mk (basis_elements_linear_independent_laurent_pole_base_change A) (span_of_basis_is_top_laurent_pole_base_change hA)
  set nested_bool_fin_sum_type := Algebra.TensorProduct.basis E A_j_is_valid_bound
  set w : {k // has_element_of_pole_order A k} → E⸨X⸩ := fun k => (normalized_pole_element A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    linear_indep_on_pole_elements (fun k => (normalized_pole_element A k).map (algebraMap F E)) {k | has_element_of_pole_order A k}
      fun k hk => nonzero_and_order_of_pole (pole_preserved_under_map E (normalized_pole_element_has_pole hk))
  have hφ : ∀ x, tensor_product_to_base_change A E x = Finsupp.linearCombination E w (nested_bool_fin_sum_type.repr x) := by
    intro x
    conv_lhs => rw [← nested_bool_fin_sum_type.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      tensor_product_map_simple_tensor]
    rfl
  intro x y h
  apply nested_bool_fin_sum_type.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem extend_nonneg_order_algebra_hom {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : cast_succ_2 A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), map_mem_base_change E a.2⟩ = ι a := by
  have := scalar_tower_F_E_power_series (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (tensor_product_to_base_change A E) (tensor_product_map_injective_laurent_pole_base_change hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (range_eq_base_change A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (range_eq_base_change A E).symm ⟨a.1.map (algebraMap F E), map_mem_base_change E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = tensor_product_to_base_change A E (1 ⊗ₜ a)
    rw [tensor_product_map_simple_tensor, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (range_eq_base_change A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.laurent_pole_base_change
