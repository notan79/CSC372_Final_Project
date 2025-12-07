#include <limits.h>

/*@ axiomatic VModel {
      logic integer V(integer k);
  }
*/


/*@
  // Preconditions:
  requires n >= 0;
  requires \valid_read(a + (0 .. n-1));
  requires \forall integer k; 0 <= k < n ==> a[k] == V(k);

  // Post-conditions:
  ensures \result == 1 <==>
          (\forall integer i, j; 0 <= i < j < n ==> a[i] > a[j]);

  ensures \result == 0 <==>
          (\exists integer i, j; 0 <= i < j < n && a[i] <= a[j]);

  assigns \nothing;
*/
int is_strict_desc_satisfy(const int *a, int n){
    int desc = 1;

    // add your code here
    int i;

    /*@
      // 1. BOUNDS: Relax upper bound to 'n' to handle empty array case (n=0)
      loop invariant 0 <= i <= n;
      
      // 2. STATE: Assert that if we are still looping, desc must be 1
      loop invariant desc == 1;

      // 3. TRANSITIVITY: Track that the subarray seen SO FAR (0..i) is sorted
      loop invariant \forall integer k, l; 0 <= k < l <= i ==> a[k] > a[l];
      
      // 4. MODIFICATIONS: Explicitly state what changes in the loop
      loop assigns i, desc;
      
      loop variant n - 1 - i;
    */
    for (i = 0; i < n - 1; i++) {
        if (a[i] <= a[i + 1]) {
            desc = 0;
            break;
        }
    }

    return desc;
}

/*@
  // Preconditions:
  requires n >= 0;
  requires \valid_read(a + (0 .. n-1));
  requires \forall integer k; 0 <= k < n ==> a[k] == V(k);

  // Post-conditions:
  ensures \result == 1 <==>
          (\forall integer i, j; 0 <= i < j < n ==> a[i] > a[j]);

  ensures \result == 0 <==>
          (\exists integer i, j; 0 <= i < j < n && a[i] <= a[j]);

  assigns \nothing;
*/
int is_strict_desc_falsify(const int *a, int n){
    int desc = 1;

    // add your code here
    int i;

    /*@
      loop invariant 0 <= i <= n - 1;
      loop invariant \forall integer k; 0 <= k < i ==> a[k] > a[k+1];
      loop variant n - 1 - i;
    */
    for (i = 0; i < n - 1; i++) {
        if (a[i] <= a[i + 1]) {
            desc = 0;
            break;
        }
    }

    return desc;
}
